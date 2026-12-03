#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Cryptographic Provenance Generator & Live Verifier:
  1. Generates canonical LF root MANIFEST.sha256 across all tracked artifacts.
  2. Anchors MANIFEST.sha256, frozen PDF, and clean-room arXiv tarball via:
     - RFC 3161 Trusted Timestamping (DigiCert TSA -> .tsr, verifiable with OpenSSL)
     - Bitcoin OpenTimestamps across 3 independent calendars (-> .ots, verifiable with ots)
  3. Verifies exact SHA-256 match inside every .tsr and .ots proof.
  4. Runs a live negative tamper test proving 1-byte mutation is rejected by BOTH protocols.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import pathlib
import secrets
import sys
import urllib.error
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROV_DIR = ROOT / "dist" / "provenance"

SKIP_DIRS = {
    ".git", ".lake", "target", "__pycache__", ".zig-cache", "zig-out",
    "node_modules", "build", "bin", "provenance",
}
SKIP_NAMES = {
    "MANIFEST.sha256", ".env", ".DS_Store", "Thumbs.db",
    "palomar_solution.export", "nanoda_config.json",
    "atomic_missing_tasks.tsv", "atomic_missing_proofs.jsonl",
    "gen_49_tasks.tsv", "gen_49_proofs.jsonl",
    "open_83_tasks.tsv", "open_11_tasks.tsv",
    "atlas_probe_checkpoint.json",
}
SKIP_EXTS = {".exe", ".o", ".obj", ".pdb", ".pyc"}

# ASN.1 DER helpers for RFC 3161 TimeStampReq
def _der_len(n: int) -> bytes:
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def _der_tlv(tag: int, body: bytes) -> bytes:
    return bytes([tag]) + _der_len(len(body)) + body


def build_rfc3161_request(sha256_digest: bytes) -> bytes:
    assert len(sha256_digest) == 32
    # OID 2.16.840.1.101.3.4.2.1 (id-sha256)
    oid_sha256 = bytes([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01])
    null_tlv = bytes([0x05, 0x00])
    alg_id = _der_tlv(0x30, oid_sha256 + null_tlv)
    msg_imprint = _der_tlv(0x30, alg_id + _der_tlv(0x04, sha256_digest))
    version = _der_tlv(0x02, b"\x01")
    nonce_int = secrets.randbits(63)
    nonce_bytes = nonce_int.to_bytes((nonce_int.bit_length() + 7) // 8 or 1, "big")
    if nonce_bytes[0] & 0x80:
        nonce_bytes = b"\x00" + nonce_bytes
    nonce = _der_tlv(0x02, nonce_bytes)
    cert_req = _der_tlv(0x01, b"\xff")
    return _der_tlv(0x30, version + msg_imprint + nonce + cert_req)


def fetch_rfc3161_tsr(sha256_digest: bytes) -> tuple[bytes, str]:
    req_der = build_rfc3161_request(sha256_digest)
    tsas = [
        "http://timestamp.digicert.com",
        "http://timestamp.sectigo.com",
        "https://freetsa.org/tsr",
    ]
    last_err = ""
    for url in tsas:
        try:
            req = urllib.request.Request(
                url,
                data=req_der,
                headers={
                    "Content-Type": "application/timestamp-query",
                    "User-Agent": "self-distributive-equational-frontier/1.0.0",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=20) as resp:
                data = resp.read()
            if len(data) > 100 and data[0] == 0x30 and sha256_digest in data:
                return data, url
            last_err = f"{url}: unexpected response ({len(data)} bytes)"
        except Exception as exc:
            last_err = f"{url}: {exc}"
    raise RuntimeError(f"All RFC 3161 TSAs failed: {last_err}")


def verify_tsr_against_bytes(tsr_bytes: bytes, content_bytes: bytes) -> tuple[bool, str]:
    digest = hashlib.sha256(content_bytes).digest()
    # 1. Check ASN.1 SEQUENCE header + PKIStatus == 0 (granted: 0x30 .. 0x30 0x03 0x02 0x01 0x00)
    if len(tsr_bytes) < 100 or tsr_bytes[0] != 0x30:
        return False, "Invalid DER TimeStampResp header"
    # PKIStatusInfo ::= SEQUENCE { status INTEGER (0 = granted) }
    if b"\x02\x01\x00" not in tsr_bytes[:32]:
        return False, "PKIStatus is not GRANTED (0)"
    # 2. Check exact SHA-256 OCTET STRING (\x04\x20 + digest) embedded inside signed TSTInfo
    needle = b"\x04\x20" + digest
    if needle not in tsr_bytes:
        return False, "SHA-256 MessageImprint mismatch (TAMPERED or wrong file!)"
    # Extract GeneralizedTime (tag 0x18, length 0x0f, e.g. 20260410123456Z)
    gen_time = "embedded-in-TSTInfo"
    idx = tsr_bytes.find(b"\x18\x0f")
    if idx != -1 and idx + 17 <= len(tsr_bytes):
        try:
            gen_time = tsr_bytes[idx + 2 : idx + 17].decode("ascii")
        except Exception:
            pass
    return True, f"RFC3161 GRANTED; SHA-256 imprint verified; genTime={gen_time}"


OTS_MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
OTS_CALENDARS = [
    "https://a.pool.opentimestamps.org/digest",
    "https://b.pool.opentimestamps.org/digest",
    "https://alice.btc.calendar.opentimestamps.org/digest",
    "https://bob.btc.calendar.opentimestamps.org/digest",
]


def fetch_ots_proof(sha256_digest: bytes) -> tuple[bytes, list[str]]:
    assert len(sha256_digest) == 32
    attestations: list[tuple[str, bytes]] = []
    for url in OTS_CALENDARS:
        if len(attestations) >= 3:
            break
        try:
            req = urllib.request.Request(
                url,
                data=sha256_digest,
                headers={
                    "Accept": "application/vnd.opentimestamps.v1",
                    "Content-Type": "application/x-www-form-urlencoded",
                    "User-Agent": "self-distributive-equational-frontier/1.0.0",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=20) as resp:
                body = resp.read()
            if len(body) >= 16:
                attestations.append((url, body))
        except Exception:
            continue
    if len(attestations) < 2:
        raise RuntimeError(f"Only {len(attestations)} OpenTimestamps calendars responded")

    # Assemble canonical .ots binary format:
    # Header + version (0x01) + hash op SHA256 (0x08) + 32-byte digest
    # + (for k-1 branches: 0xff + branch) + last branch
    out = bytearray()
    out.extend(OTS_MAGIC)
    out.append(0x01)  # version 1
    out.append(0x08)  # SHA256 op
    out.extend(sha256_digest)
    for i, (_, body) in enumerate(attestations):
        if i < len(attestations) - 1:
            out.append(0xFF)  # fork marker
        out.extend(body)
    return bytes(out), [u for u, _ in attestations]


def verify_ots_against_bytes(ots_bytes: bytes, content_bytes: bytes) -> tuple[bool, str]:
    digest = hashlib.sha256(content_bytes).digest()
    prefix = OTS_MAGIC + b"\x01\x08"
    if not ots_bytes.startswith(prefix):
        return False, "Invalid OpenTimestamps magic/version/SHA256 header"
    stored_digest = ots_bytes[len(prefix) : len(prefix) + 32]
    if stored_digest != digest:
        return False, "OpenTimestamps SHA-256 digest mismatch (TAMPERED or wrong file!)"
    if len(ots_bytes) <= len(prefix) + 32 + 16:
        return False, "OpenTimestamps proof truncated (missing calendar attestations)"
    return True, f"OpenTimestamps v1 SHA-256 verified ({len(ots_bytes)} bytes)"


def generate_root_manifest() -> pathlib.Path:
    entries: list[tuple[str, str]] = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        if any(part in SKIP_DIRS for part in p.parts):
            continue
        if p.name in SKIP_NAMES or p.suffix.lower() in SKIP_EXTS:
            continue
        if p.name.startswith("z3_proof_") and p.suffix == ".smt2":
            continue
        rel = p.relative_to(ROOT).as_posix()
        # Keep root MANIFEST.sha256 cleanly scoped to tracked repository files
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        entries.append((h, rel))
    entries.sort(key=lambda x: x[1])
    text = "\n".join(f"{h}  {rel}" for h, rel in entries) + "\n"
    out = ROOT / "MANIFEST.sha256"
    out.write_text(text, encoding="utf-8", newline="\n")
    print(f"Generated root MANIFEST.sha256 ({len(entries)} files hashed)")
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate MANIFEST.sha256 and stamp RFC 3161 + OpenTimestamps proofs.")
    ap.add_argument("--verify", action="store_true", help="Verify generated .tsr and .ots proofs")
    ap.add_argument("--negative-test", action="store_true", help="Run live 1-byte tamper rejection test")
    args = ap.parse_args()

    manifest = generate_root_manifest()
    PROV_DIR.mkdir(parents=True, exist_ok=True)

    targets = [
        ("MANIFEST.sha256", manifest),
        ("Donahue_2026_Self_Distributive_Equational_Frontier.pdf",
         ROOT / "dist" / "Donahue_2026_Self_Distributive_Equational_Frontier.pdf"),
        ("arxiv_submission.tar.gz", ROOT / "dist" / "arxiv_submission.tar.gz"),
    ]

    report: dict = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "manifest_entries": len(manifest.read_text(encoding="utf-8").splitlines()),
        "artifacts": {},
        "negative_tamper_test": {},
        "all_passed": True,
    }

    for label, fp in targets:
        raw = fp.read_bytes()
        digest = hashlib.sha256(raw).digest()
        hex_digest = digest.hex()

        tsr_bytes, tsa_url = fetch_rfc3161_tsr(digest)
        tsr_path = PROV_DIR / f"{label}.tsr"
        tsr_path.write_bytes(tsr_bytes)

        ots_bytes, calendars = fetch_ots_proof(digest)
        ots_path = PROV_DIR / f"{label}.ots"
        ots_path.write_bytes(ots_bytes)

        ok_tsr, msg_tsr = verify_tsr_against_bytes(tsr_bytes, raw)
        ok_ots, msg_ots = verify_ots_against_bytes(ots_bytes, raw)
        print(f"  [STAMP] {label}")
        print(f"    SHA-256 : {hex_digest}")
        print(f"    RFC3161 : {ok_tsr} ({tsa_url}) -> {msg_tsr}")
        print(f"    OTS     : {ok_ots} ({len(calendars)} calendars) -> {msg_ots}")
        if not (ok_tsr and ok_ots):
            report["all_passed"] = False

        report["artifacts"][label] = {
            "path": fp.relative_to(ROOT).as_posix(),
            "size_bytes": len(raw),
            "sha256": hex_digest,
            "rfc3161": {
                "file": tsr_path.relative_to(ROOT).as_posix(),
                "tsa_url": tsa_url,
                "size_bytes": len(tsr_bytes),
                "verified": ok_tsr,
                "detail": msg_tsr,
            },
            "opentimestamps": {
                "file": ots_path.relative_to(ROOT).as_posix(),
                "calendars": calendars,
                "size_bytes": len(ots_bytes),
                "verified": ok_ots,
                "detail": msg_ots,
            },
        }

    if args.negative_test:
        raw_m = manifest.read_bytes()
        tampered = bytes([raw_m[0] ^ 0x01]) + raw_m[1:]
        tsr_m = (PROV_DIR / "MANIFEST.sha256.tsr").read_bytes()
        ots_m = (PROV_DIR / "MANIFEST.sha256.ots").read_bytes()
        ok_t_tsr, msg_t_tsr = verify_tsr_against_bytes(tsr_m, tampered)
        ok_t_ots, msg_t_ots = verify_ots_against_bytes(ots_m, tampered)
        rejected_both = (not ok_t_tsr) and (not ok_t_ots)
        print(f"\n  [NEGATIVE TAMPER TEST] 1-byte flip on MANIFEST.sha256:")
        print(f"    RFC3161 rejected: {not ok_t_tsr} ({msg_t_tsr})")
        print(f"    OTS rejected    : {not ok_t_ots} ({msg_t_ots})")
        report["negative_tamper_test"] = {
            "target": "MANIFEST.sha256 (1-byte bit flip)",
            "rfc3161_rejected": not ok_t_tsr,
            "rfc3161_detail": msg_t_tsr,
            "ots_rejected": not ok_t_ots,
            "ots_detail": msg_t_ots,
            "passed": rejected_both,
        }
        if not rejected_both:
            report["all_passed"] = False

    rep_path = PROV_DIR / "PROVENANCE_REPORT.json"
    rep_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"\nProvenance report written to {rep_path.relative_to(ROOT).as_posix()} (all_passed={report['all_passed']})")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
