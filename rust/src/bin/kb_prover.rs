// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//! High-speed zero-dependency `#![forbid(unsafe_code)]` Rust Equational Prover
//! (Given-Clause Paramodulation / Unfailing Knuth-Bendix Completion modulo LD)
//! with exact proof-trace export for Lean 4 reconstruction.

#![forbid(unsafe_code)]

use std::collections::{BinaryHeap, HashMap, HashSet};
use std::cmp::Ordering;
use std::env;
use std::fs;
use std::time::Instant;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Term {
    Var(u8),
    Op(Box<Term>, Box<Term>),
}

impl Term {
    fn size(&self) -> usize {
        match self {
            Term::Var(_) => 1,
            Term::Op(l, r) => 1 + l.size() + r.size(),
        }
    }

    fn max_var(&self) -> Option<u8> {
        match self {
            Term::Var(v) => Some(*v),
            Term::Op(l, r) => match (l.max_var(), r.max_var()) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (a, b) => a.or(b),
            },
        }
    }

    fn occurs(&self, v: u8) -> bool {
        match self {
            Term::Var(u) => *u == v,
            Term::Op(l, r) => l.occurs(v) || r.occurs(v),
        }
    }

    fn shift_vars(&self, offset: u8) -> Term {
        match self {
            Term::Var(v) => Term::Var(v + offset),
            Term::Op(l, r) => Term::Op(Box::new(l.shift_vars(offset)), Box::new(r.shift_vars(offset))),
        }
    }

    fn apply_subst(&self, s: &HashMap<u8, Term>) -> Term {
        match self {
            Term::Var(v) => s.get(v).cloned().unwrap_or(Term::Var(*v)),
            Term::Op(l, r) => Term::Op(Box::new(l.apply_subst(s)), Box::new(r.apply_subst(s))),
        }
    }

    fn replace_at(&self, path: &[bool], repl: &Term) -> Term {
        if path.is_empty() {
            return repl.clone();
        }
        match self {
            Term::Var(_) => unreachable!(),
            Term::Op(l, r) => {
                if !path[0] {
                    Term::Op(Box::new(l.replace_at(&path[1..], repl)), r.clone())
                } else {
                    Term::Op(l.clone(), Box::new(r.replace_at(&path[1..], repl)))
                }
            }
        }
    }

    fn subterms_with_paths<'a>(&'a self, path: &mut Vec<bool>, out: &mut Vec<(Vec<bool>, &'a Term)>) {
        out.push((path.clone(), self));
        if let Term::Op(l, r) = self {
            path.push(false);
            l.subterms_with_paths(path, out);
            path.pop();
            path.push(true);
            r.subterms_with_paths(path, out);
            path.pop();
        }
    }

    #[allow(dead_code)]
    fn format_lean(&self) -> String {
        let names = ["x", "y", "z", "w", "u", "v", "a", "b", "c", "d", "e", "f"];
        match self {
            Term::Var(v) => {
                if (*v as usize) < names.len() {
                    names[*v as usize].to_string()
                } else {
                    format!("v{}", v)
                }
            }
            Term::Op(l, r) => format!("({} ▷ {})", l.format_lean(), r.format_lean()),
        }
    }

    fn to_json(&self) -> String {
        match self {
            Term::Var(v) => format!("{}", v),
            Term::Op(l, r) => format!("[{},{}]", l.to_json(), r.to_json()),
        }
    }
}

fn unify(t1: &Term, t2: &Term) -> Option<HashMap<u8, Term>> {
    let mut stack = vec![(t1.clone(), t2.clone())];
    let mut subst: HashMap<u8, Term> = HashMap::new();
    while let Some((a, b)) = stack.pop() {
        let a = a.apply_subst(&subst);
        let b = b.apply_subst(&subst);
        if a == b {
            continue;
        }
        match (a, b) {
            (Term::Var(v), t) | (t, Term::Var(v)) => {
                if t.occurs(v) {
                    return None;
                }
                let mut single = HashMap::new();
                single.insert(v, t.clone());
                for val in subst.values_mut() {
                    *val = val.apply_subst(&single);
                }
                subst.insert(v, t);
            }
            (Term::Op(l1, r1), Term::Op(l2, r2)) => {
                stack.push((*l1, *l2));
                stack.push((*r1, *r2));
            }
        }
    }
    Some(subst)
}

fn match_pat(pat: &Term, tgt: &Term, env: &mut HashMap<u8, Term>) -> bool {
    match pat {
        Term::Var(v) => {
            if let Some(prev) = env.get(v) {
                prev == tgt
            } else {
                env.insert(*v, tgt.clone());
                true
            }
        }
        Term::Op(pl, pr) => {
            if let Term::Op(tl, tr) = tgt {
                match_pat(pl, tl, env) && match_pat(pr, tr, env)
            } else {
                false
            }
        }
    }
}

fn canonicalize_eq(lhs: &Term, rhs: &Term) -> (Term, Term, bool) {
    fn norm(a: &Term, b: &Term) -> (Term, Term) {
        let mut map: HashMap<u8, u8> = HashMap::new();
        fn rel(t: &Term, map: &mut HashMap<u8, u8>) -> Term {
            match t {
                Term::Var(v) => {
                    let next = map.len() as u8;
                    let nv = *map.entry(*v).or_insert(next);
                    Term::Var(nv)
                }
                Term::Op(l, r) => Term::Op(Box::new(rel(l, map)), Box::new(rel(r, map))),
            }
        }
        (rel(a, &mut map), rel(b, &mut map))
    }
    let p1 = norm(lhs, rhs);
    let p2 = norm(rhs, lhs);
    if p1 <= p2 {
        (p1.0, p1.1, false)
    } else {
        (p2.0, p2.1, true)
    }
}

/// Demodulate (rewrite) a term using strictly size-reducing oriented rules (with proof trace).
#[derive(Clone, Debug)]
struct RewriteStep {
    rule_id: usize,
    rule_flipped: bool,
    path: Vec<bool>,
    subst: Vec<(u8, Term)>,
}

#[derive(Clone, Debug)]
enum Origin {
    AxiomLD,
    AxiomEi,
    Paramod {
        from_id: usize,
        from_flipped: bool,
        into_id: usize,
        into_side_rhs: bool,
        path: Vec<bool>,
        // unifier on original vars of `from` and shifted vars of `into`
        from_subst: Vec<(u8, Term)>,
        into_subst: Vec<(u8, Term)>,
        // demodulation steps on resulting lhs and rhs
        demod_lhs: Vec<RewriteStep>,
        demod_rhs: Vec<RewriteStep>,
        canon_flipped: bool,
    },
}

#[derive(Clone, Debug)]
struct Equation {
    id: usize,
    lhs: Term,
    rhs: Term,
    origin: Origin,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct QueueItem {
    weight: usize,
    id: usize,
}

impl Ord for QueueItem {
    fn cmp(&self, other: &Self) -> Ordering {
        other.weight.cmp(&self.weight).then_with(|| other.id.cmp(&self.id))
    }
}

impl PartialOrd for QueueItem {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn subsumes(eq_lhs: &Term, eq_rhs: &Term, goal_lhs: &Term, goal_rhs: &Term) -> Option<(bool, HashMap<u8, Term>)> {
    let mut env = HashMap::new();
    if match_pat(eq_lhs, goal_lhs, &mut env) && match_pat(eq_rhs, goal_rhs, &mut env) {
        return Some((false, env));
    }
    let mut env2 = HashMap::new();
    if match_pat(eq_rhs, goal_lhs, &mut env2) && match_pat(eq_lhs, goal_rhs, &mut env2) {
        return Some((true, env2));
    }
    None
}

fn demodulate(term: &Term, rules: &[(usize, bool, Term, Term)], max_steps: usize) -> (Term, Vec<RewriteStep>) {
    let mut cur = term.clone();
    let mut trace = Vec::new();
    for _ in 0..max_steps {
        let mut applied = false;
        let mut subs = Vec::new();
        let mut path = Vec::new();
        cur.subterms_with_paths(&mut path, &mut subs);
        'outer: for (p, st) in subs {
            for (rid, flipped, pat, repl) in rules {
                let mut env = HashMap::new();
                if match_pat(pat, st, &mut env) {
                    let new_sub = repl.apply_subst(&env);
                    if new_sub != *st {
                        cur = cur.replace_at(&p, &new_sub);
                        let mut svec: Vec<(u8, Term)> = env.into_iter().collect();
                        svec.sort_by_key(|(k, _)| *k);
                        trace.push(RewriteStep {
                            rule_id: *rid,
                            rule_flipped: *flipped,
                            path: p,
                            subst: svec,
                        });
                        applied = true;
                        break 'outer;
                    }
                }
            }
        }
        if !applied {
            break;
        }
    }
    (cur, trace)
}

fn check_goal(
    eqs: &[Equation],
    rules: &[(usize, bool, Term, Term)],
    goal_lhs: &Term,
    goal_rhs: &Term,
) -> Option<String> {
    // 1. Check direct subsumption by any derived equation
    for eq in eqs {
        if let Some((flipped, env)) = subsumes(&eq.lhs, &eq.rhs, goal_lhs, goal_rhs) {
            let mut svec: Vec<(u8, Term)> = env.into_iter().collect();
            svec.sort_by_key(|(k, _)| *k);
            return Some(format!(
                "{{\"kind\":\"direct\",\"eq_id\":{},\"flipped\":{},\"subst\":[{}]}}",
                eq.id,
                flipped,
                svec.iter().map(|(k, v)| format!("[{},{}]", k, v.to_json())).collect::<Vec<_>>().join(",")
            ));
        }
    }
    // 2. Check if demodulating goal_lhs and goal_rhs makes them equal or subsumed!
    let (dl, tr_l) = demodulate(goal_lhs, rules, 32);
    let (dr, tr_r) = demodulate(goal_rhs, rules, 32);
    if dl == dr {
        return Some(format!(
            "{{\"kind\":\"demod_eq\",\"demod_lhs\":{},\"demod_rhs\":{}}}",
            steps_to_json(&tr_l),
            steps_to_json(&tr_r)
        ));
    }
    for eq in eqs {
        if let Some((flipped, env)) = subsumes(&eq.lhs, &eq.rhs, &dl, &dr) {
            let mut svec: Vec<(u8, Term)> = env.into_iter().collect();
            svec.sort_by_key(|(k, _)| *k);
            return Some(format!(
                "{{\"kind\":\"demod_direct\",\"eq_id\":{},\"flipped\":{},\"subst\":[{}],\"demod_lhs\":{},\"demod_rhs\":{}}}",
                eq.id,
                flipped,
                svec.iter().map(|(k, v)| format!("[{},{}]", k, v.to_json())).collect::<Vec<_>>().join(","),
                steps_to_json(&tr_l),
                steps_to_json(&tr_r)
            ));
        }
    }
    None
}

fn steps_to_json(steps: &[RewriteStep]) -> String {
    let items: Vec<String> = steps
        .iter()
        .map(|s| {
            let p: Vec<&str> = s.path.iter().map(|b| if *b { "1" } else { "0" }).collect();
            let sv: Vec<String> = s.subst.iter().map(|(k, v)| format!("[{},{}]", k, v.to_json())).collect();
            format!(
                "{{\"rule_id\":{},\"flipped\":{},\"path\":[{}],\"subst\":[{}]}}",
                s.rule_id,
                s.rule_flipped,
                p.join(","),
                sv.join(",")
            )
        })
        .collect();
    format!("[{}]", items.join(","))
}

fn prove_kb(
    ax_lhs: Term,
    ax_rhs: Term,
    goal_lhs: Term,
    goal_rhs: Term,
    max_given: usize,
    max_term_size: usize,
    max_vars: u8,
) -> Option<(Vec<Equation>, String)> {
    // LD: x ▷ (y ▷ z) = (x ▷ y) ▷ (x ▷ z)
    let ld_lhs = Term::Op(
        Box::new(Term::Var(0)),
        Box::new(Term::Op(Box::new(Term::Var(1)), Box::new(Term::Var(2)))),
    );
    let ld_rhs = Term::Op(
        Box::new(Term::Op(Box::new(Term::Var(0)), Box::new(Term::Var(1)))),
        Box::new(Term::Op(Box::new(Term::Var(0)), Box::new(Term::Var(2)))),
    );

    let mut all_eqs: Vec<Equation> = Vec::new();
    let mut seen: HashSet<(Term, Term)> = HashSet::new();
    let mut rules: Vec<(usize, bool, Term, Term)> = Vec::new();
    let mut queue: BinaryHeap<QueueItem> = BinaryHeap::new();
    let mut active: Vec<usize> = Vec::new();

    let add_eq = |lhs: Term, rhs: Term, origin: Origin, all_eqs: &mut Vec<Equation>, seen: &mut HashSet<(Term, Term)>, rules: &mut Vec<(usize, bool, Term, Term)>, queue: &mut BinaryHeap<QueueItem>| -> Option<usize> {
        if lhs == rhs {
            return None;
        }
        let max_v = lhs.max_var().unwrap_or(0).max(rhs.max_var().unwrap_or(0));
        if max_v >= max_vars {
            return None;
        }
        if lhs.size() > max_term_size || rhs.size() > max_term_size {
            return None;
        }
        let (cl, cr, flipped) = canonicalize_eq(&lhs, &rhs);
        let origin = match origin {
            Origin::Paramod { from_id, from_flipped, into_id, into_side_rhs, path, from_subst, into_subst, demod_lhs, demod_rhs, .. } => {
                Origin::Paramod { from_id, from_flipped, into_id, into_side_rhs, path, from_subst, into_subst, demod_lhs, demod_rhs, canon_flipped: flipped }
            }
            o => o,
        };
        if seen.contains(&(cl.clone(), cr.clone())) {
            return None;
        }
        seen.insert((cl.clone(), cr.clone()));
        let id = all_eqs.len();
        // Add strictly size-reducing rewrite rule (preserving variables: vars(rhs) ⊆ vars(lhs))!
        fn vars_subset(sub: &Term, sup: &Term) -> bool {
            match sub {
                Term::Var(v) => sup.occurs(*v),
                Term::Op(l, r) => vars_subset(l, sup) && vars_subset(r, sup),
            }
        }
        if cl.size() > cr.size() && vars_subset(&cr, &cl) && !matches!(cl, Term::Var(_)) {
            rules.push((id, false, cl.clone(), cr.clone()));
        } else if cr.size() > cl.size() && vars_subset(&cl, &cr) && !matches!(cr, Term::Var(_)) {
            rules.push((id, true, cr.clone(), cl.clone()));
        }
        // Weight prefers small equations with fewer variables
        let weight = cl.size() + cr.size() + (max_v as usize);
        all_eqs.push(Equation { id, lhs: cl, rhs: cr, origin });
        queue.push(QueueItem { weight, id });
        Some(id)
    };

    // Add LD (id 0) and E_i (id 1)
    all_eqs.push(Equation { id: 0, lhs: ld_lhs.clone(), rhs: ld_rhs.clone(), origin: Origin::AxiomLD });
    let c0 = canonicalize_eq(&ld_lhs, &ld_rhs);
    seen.insert((c0.0, c0.1));
    queue.push(QueueItem { weight: 10, id: 0 });

    all_eqs.push(Equation { id: 1, lhs: ax_lhs.clone(), rhs: ax_rhs.clone(), origin: Origin::AxiomEi });
    let c1 = canonicalize_eq(&ax_lhs, &ax_rhs);
    seen.insert((c1.0, c1.1));
    queue.push(QueueItem { weight: ax_lhs.size() + ax_rhs.size(), id: 1 });
    // Register rewrite rule for E_i if reducing
    {
        fn vars_subset(sub: &Term, sup: &Term) -> bool {
            match sub {
                Term::Var(v) => sup.occurs(*v),
                Term::Op(l, r) => vars_subset(l, sup) && vars_subset(r, sup),
            }
        }
        if ax_lhs.size() > ax_rhs.size() && vars_subset(&ax_rhs, &ax_lhs) && !matches!(ax_lhs, Term::Var(_)) {
            rules.push((1, false, ax_lhs.clone(), ax_rhs.clone()));
        } else if ax_rhs.size() > ax_lhs.size() && vars_subset(&ax_lhs, &ax_rhs) && !matches!(ax_rhs, Term::Var(_)) {
            rules.push((1, true, ax_rhs.clone(), ax_lhs.clone()));
        }
    }

    if let Some(cert) = check_goal(&all_eqs, &rules, &goal_lhs, &goal_rhs) {
        return Some((all_eqs, cert));
    }

    let mut steps_done = 0usize;
    while let Some(item) = queue.pop() {
        if steps_done >= max_given {
            break;
        }
        steps_done += 1;
        let gid = item.id;
        active.push(gid);

        // Paramodulate between `gid` and every equation in `active` (in both roles!)
        let active_snap = active.clone();
        for &aid in &active_snap {
            let pairs = if gid == aid {
                vec![(gid, aid)]
            } else {
                vec![(gid, aid), (aid, gid)]
            };
            for (from_id, into_id) in pairs {
                let from_eq = all_eqs[from_id].clone();
                let into_eq = all_eqs[into_id].clone();
                // Shift `into_eq` variables so they are disjoint from `from_eq`
                let shift = from_eq.lhs.max_var().unwrap_or(0).max(from_eq.rhs.max_var().unwrap_or(0)) + 1;
                let into_l = into_eq.lhs.shift_vars(shift);
                let into_r = into_eq.rhs.shift_vars(shift);

                let from_orients = [
                    (false, &from_eq.lhs, &from_eq.rhs),
                    (true, &from_eq.rhs, &from_eq.lhs),
                ];
                let into_sides = [
                    (false, &into_l, &into_r),
                    (true, &into_r, &into_l),
                ];

                for &(from_flipped, fl, fr) in &from_orients {
                    // Don't paramodulate FROM a bare variable (explosive!), except at root when size tiny
                    let from_is_var = matches!(fl, Term::Var(_));
                    for &(into_side_rhs, target_side, other_side) in &into_sides {
                        let mut subs = Vec::new();
                        let mut path = Vec::new();
                        target_side.subterms_with_paths(&mut path, &mut subs);
                        for (p, st) in subs {
                            // Standard superposition restriction: never paramodulate INTO a bare variable!
                            if matches!(st, Term::Var(_)) {
                                continue;
                            }
                            if from_is_var {
                                // Only allow var-left axiom (like x = T) at root or depth <= 1 on non-LD eqs
                                if p.len() > 1 || from_id == 0 {
                                    continue;
                                }
                            }
                            if let Some(sigma) = unify(fl, st) {
                                let new_target_raw = target_side.replace_at(&p, fr).apply_subst(&sigma);
                                let new_other_raw = other_side.apply_subst(&sigma);
                                if new_target_raw == new_other_raw {
                                    continue;
                                }
                                if new_target_raw.size() > max_term_size + 4 || new_other_raw.size() > max_term_size + 4 {
                                    continue;
                                }
                                let (nl, dl) = demodulate(&new_target_raw, &rules, 16);
                                let (nr, dr) = demodulate(&new_other_raw, &rules, 16);
                                if nl == nr {
                                    continue;
                                }
                                // Split sigma into from_subst and into_subst for exact proof replay!
                                let mut from_subst = Vec::new();
                                let mut into_subst = Vec::new();
                                for v in 0..shift {
                                    if from_eq.lhs.occurs(v) || from_eq.rhs.occurs(v) {
                                        let val = sigma.get(&v).cloned().unwrap_or(Term::Var(v));
                                        from_subst.push((v, val));
                                    }
                                }
                                let into_max = into_eq.lhs.max_var().unwrap_or(0).max(into_eq.rhs.max_var().unwrap_or(0));
                                for v in 0..=into_max {
                                    if into_eq.lhs.occurs(v) || into_eq.rhs.occurs(v) {
                                        let sv = v + shift;
                                        let val = sigma.get(&sv).cloned().unwrap_or(Term::Var(sv));
                                        into_subst.push((v, val));
                                    }
                                }
                                let origin = Origin::Paramod {
                                    from_id,
                                    from_flipped,
                                    into_id,
                                    into_side_rhs,
                                    path: p,
                                    from_subst,
                                    into_subst,
                                    demod_lhs: dl,
                                    demod_rhs: dr,
                                    canon_flipped: false,
                                };
                                if let Some(new_id) = add_eq(nl, nr, origin, &mut all_eqs, &mut seen, &mut rules, &mut queue) {
                                    // Quick goal check on newly added equation (and periodically full demod check)
                                    let eq_ref = &all_eqs[new_id];
                                    if let Some((flipped, env)) = subsumes(&eq_ref.lhs, &eq_ref.rhs, &goal_lhs, &goal_rhs) {
                                        let mut svec: Vec<(u8, Term)> = env.into_iter().collect();
                                        svec.sort_by_key(|(k, _)| *k);
                                        let cert = format!(
                                            "{{\"kind\":\"direct\",\"eq_id\":{},\"flipped\":{},\"subst\":[{}]}}",
                                            new_id,
                                            flipped,
                                            svec.iter().map(|(k, v)| format!("[{},{}]", k, v.to_json())).collect::<Vec<_>>().join(",")
                                        );
                                        return Some((all_eqs, cert));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if steps_done.is_multiple_of(10)
            && let Some(cert) = check_goal(&all_eqs, &rules, &goal_lhs, &goal_rhs)
        {
            return Some((all_eqs, cert));
        }
    }
    if let Some(cert) = check_goal(&all_eqs, &rules, &goal_lhs, &goal_rhs) {
        return Some((all_eqs, cert));
    }
    None
}

// Simple recursive parser for s-expression term strings: e.g. "0" or "(0 1)"
fn parse_sexpr(s: &str) -> Term {
    let bytes = s.trim().as_bytes();
    let mut pos = 0usize;
    fn parse_one(b: &[u8], pos: &mut usize) -> Term {
        while *pos < b.len() && b[*pos].is_ascii_whitespace() {
            *pos += 1;
        }
        if b[*pos] == b'(' {
            *pos += 1;
            let l = parse_one(b, pos);
            let r = parse_one(b, pos);
            while *pos < b.len() && b[*pos].is_ascii_whitespace() {
                *pos += 1;
            }
            assert_eq!(b[*pos], b')');
            *pos += 1;
            Term::Op(Box::new(l), Box::new(r))
        } else {
            let start = *pos;
            while *pos < b.len() && b[*pos].is_ascii_digit() {
                *pos += 1;
            }
            let v: u8 = std::str::from_utf8(&b[start..*pos]).unwrap().parse().unwrap();
            Term::Var(v)
        }
    }
    parse_one(bytes, &mut pos)
}

fn export_used_proof_json(eqs: &[Equation], goal_cert: &str, a_id: usize, b_id: usize) -> String {
    // Export full equation table referenced by goal_cert (BFS backwards through origins)
    // Extract root ids mentioned in goal_cert via simple scan
    let mut needed: HashSet<usize> = HashSet::new();
    let mut stack: Vec<usize> = Vec::new();
    for key in ["\"eq_id\":", "\"rule_id\":"] {
        let mut idx = 0;
        while let Some(pos) = goal_cert[idx..].find(key) {
            let s = idx + pos + key.len();
            let rest = &goal_cert[s..];
            let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
            if let Ok(id) = rest[..end].parse::<usize>()
                && needed.insert(id)
            {
                stack.push(id);
            }
            idx = s + end;
        }
    }
    while let Some(id) = stack.pop() {
        match &eqs[id].origin {
            Origin::AxiomLD | Origin::AxiomEi => {}
            Origin::Paramod { from_id, into_id, demod_lhs, demod_rhs, .. } => {
                for &dep in &[*from_id, *into_id] {
                    if needed.insert(dep) { stack.push(dep); }
                }
                for st in demod_lhs.iter().chain(demod_rhs.iter()) {
                    if needed.insert(st.rule_id) { stack.push(st.rule_id); }
                }
            }
        }
    }
    let mut sorted_ids: Vec<usize> = needed.into_iter().collect();
    sorted_ids.sort_unstable();
    let mut eq_entries = Vec::new();
    for id in sorted_ids {
        let eq = &eqs[id];
        let orig_json = match &eq.origin {
            Origin::AxiomLD => "{\"type\":\"ld\"}".to_string(),
            Origin::AxiomEi => "{\"type\":\"ax\"}".to_string(),
            Origin::Paramod { from_id, from_flipped, into_id, into_side_rhs, path, from_subst, into_subst, demod_lhs, demod_rhs, canon_flipped } => {
                let p: Vec<&str> = path.iter().map(|b| if *b { "1" } else { "0" }).collect();
                let fs: Vec<String> = from_subst.iter().map(|(k, v)| format!("[{},{}]", k, v.to_json())).collect();
                let is: Vec<String> = into_subst.iter().map(|(k, v)| format!("[{},{}]", k, v.to_json())).collect();
                format!(
                    "{{\"type\":\"paramod\",\"from_id\":{},\"from_flipped\":{},\"into_id\":{},\"into_side_rhs\":{},\"path\":[{}],\"from_subst\":[{}],\"into_subst\":[{}],\"demod_lhs\":{},\"demod_rhs\":{},\"canon_flipped\":{}}}",
                    from_id, from_flipped, into_id, into_side_rhs, p.join(","), fs.join(","), is.join(","),
                    steps_to_json(demod_lhs), steps_to_json(demod_rhs), canon_flipped
                )
            }
        };
        eq_entries.push(format!(
            "{{\"id\":{},\"lhs\":{},\"rhs\":{},\"origin\":{}}}",
            eq.id, eq.lhs.to_json(), eq.rhs.to_json(), orig_json
        ));
    }
    format!(
        "{{\"a\":{},\"b\":{},\"steps\":[{}],\"goal\":{}}}",
        a_id, b_id, eq_entries.join(","), goal_cert
    )
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: kb_prover <tasks.tsv> <proofs_out.jsonl> [max_given] [max_term_size]");
        std::process::exit(1);
    }
    let tasks_path = &args[1];
    let out_path = &args[2];
    let max_given: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(220);
    let max_term_size: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(11);

    let content = fs::read_to_string(tasks_path).expect("read tasks.tsv");
    let t0 = Instant::now();
    let mut proved = 0usize;
    let mut failed = 0usize;
    let mut lines_out = Vec::new();
    let mut failed_list = Vec::new();

    for line in content.lines() {
        let line = line.trim();
        if line.is_empty() { continue; }
        let parts: Vec<&str> = line.split('\t').collect();
        if parts.len() < 6 { continue; }
        let a_id: usize = parts[0].parse().unwrap();
        let b_id: usize = parts[1].parse().unwrap();
        let al = parse_sexpr(parts[2]);
        let ar = parse_sexpr(parts[3]);
        let gl = parse_sexpr(parts[4]);
        let gr = parse_sexpr(parts[5]);

        if let Some((eqs, cert)) = prove_kb(al, ar, gl, gr, max_given, max_term_size, 5) {
            proved += 1;
            lines_out.push(export_used_proof_json(&eqs, &cert, a_id, b_id));
        } else {
            failed += 1;
            failed_list.push((a_id, b_id));
        }
    }
    fs::write(out_path, lines_out.join("\n") + "\n").expect("write proofs_out.jsonl");
    println!(
        "KB Prover done in {:.2}s: proved={}, remaining={}",
        t0.elapsed().as_secs_f64(),
        proved,
        failed
    );
    if !failed_list.is_empty() {
        println!("Remaining edges ({}): {:?}", failed_list.len(), &failed_list[..failed_list.len().min(30)]);
    }
}
