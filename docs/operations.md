<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Operations, Backup & Archival Mirror Protocol (`docs/operations.md`)

This repository is a self-contained mathematical research archive (not a live network service).

## Backup, Offsite Mirror, and Archival Bundle Strategy
1. **Primary Git Remote & Offsite Mirror:** Hosted on GitHub at `https://github.com/0thernes/self-distributive-equational-frontier`, pinned as a submodule inside the master archive `https://github.com/0thernes/0thernes-research-archive` with frozen PDF, SHA-256 checksum, and Software Heritage (`swh:1:rev:...`) snapshot.
2. **Offline Git Bundle:** Create a complete self-contained offline mirror bundle at any release tag via:
   ```bash
   git bundle create ../self-distributive-equational-frontier-v1.0.0.bundle --all
   ```
3. **Data & Artifact Checksums:** `MANIFEST.sha256` and `data/MANIFEST.sha256` record SHA-256 digests of all source, data, proof-audit, and frozen distribution artifacts, anchored by RFC 3161 (`.tsr`) and Bitcoin OpenTimestamps (`.ots`).
4. **Clean-Room Rebuild:** `dist/arxiv_submission.tar.gz` rebuilds offline in a clean temp directory with `tectonic -X compile main.tex` (`0` warnings, `0.00 pt` overfull).
