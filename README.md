# Calderón's Conjecture 6.4 for every quadratic order with non-square discriminant, in Lean 4

This repository contains a machine-checked Lean 4 + Mathlib proof of Conjecture 6.4 of Calderón's paper (arXiv:2608.00347, Section 6.1), the Ljunggren–Jacobsthal-type congruence for rectangular binomial coefficients, in a slightly more general form: for **every** quadratic order Z[ω] whose discriminant is not a perfect square, not only the imaginary ones.

**What is and is not new.** For imaginary quadratic orders (Δ < 0) the conjecture was already proved in Lean by the trureturing project (issue #37194, PR #37507, merged 2026-12-01). For those orders this repository is an independent formalization of known work, not a new result. The extension to real quadratic orders (Δ > 0 and not a square) is not stated in Calderón's paper. A prior-art search on 2026-12-12 (GitHub, trureturing, DeepMind's formal-papers-2026, arXiv, Zenodo) found no public statement or proof of it. We expect it is a routine adaptation, because in the existing proofs Δ < 0 is only used to show some denominators are nonzero, which "Δ is not a square" also gives. We do not call it a major result.

## The statement

Let ω² = Tω − N with T² − 4N not a perfect square, and let p > 5 be a prime that stays prime in Z[ω] (T² − 4N is not a square mod p). Calderón's rectangular binomial coefficient R(A,B;C,D) is the product of (A + Bω − (n + mω)) over 0 ≤ n < C, 0 ≤ m < D, divided by the same product with (C, D) in place of (A, B). The formal definition is in `Statement.lean`. Then for all k ≥ 1 and A ≥ C ≥ 1, B ≥ D ≥ 1,

    R(p^k A, p^k B; p^k C, p^k D) ≡ R(p^(k−1) A, p^(k−1) B; p^(k−1) C, p^(k−1) D)   (mod p^(3k))

in both coordinates of the p-adic ring Z_p[ω]. The Lean statement is `CalderonQuad64.Conj`.

`Proof.lean` contains a copy of the Conjecture 6.3 argument (namespace `CalderonQuad64.C63`) that it uses, so it is self-contained.

## How this was produced

The Lean proof was written by AI coding agents (Claude Code; the Codex and Grok seats also produced passing proofs, which are not included here) in an automated pipeline run by Alexander Sheppert, and checked by the Lean kernel. The statement was typed in separately, and a second AI auditor re-typed the definitions from the source papers and confirmed they are definitionally equal to the ones here. **No human mathematician has reviewed this, and it has not been refereed. Human expert review is still pending.** The tools involved were Claude Code, Codex, Grok Build and Antigravity; Lean did the checking.

## Credit

- **The conjectures and problems:** Kevin Calderón, *Ljunggren–Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*, [arXiv:2608.00347](https://arxiv.org/abs/2608.00347) (v1, 31 Jul 2026), Section 6.1.
- **Zixuan He**, *Local arithmetic of rectangular products on quadratic ideal lattices*, Zenodo, [doi:10.5281/zenodo.24803028](https://doi.org/10.5281/zenodo.24803028) (4 Dec 2026): formula (2.2) for Calderón's Problem 6.6, with its proof route. His note also says that the general inert shape of Conjectures 6.3 to 6.5 already has public proofs.
- **trureturing** ([the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing), branch `dev`, with dossiers on trureturing.org): merged Lean proofs, for imaginary quadratic orders, of Conjecture 6.3 (issue #13205, PR #13268, merged 2026-10-05), Conjecture 6.4 (issue #37194, PR #37507, merged 2026-12-01) and Conjecture 6.5 (issue #37209, PR #39795, merged 2026-12-04).
- **Google DeepMind, formal-papers-2026**, folder `arxiv/2608.00347`: a Lean formalization of the paper, including Conjecture 6.5 for imaginary orders.
- Related work on the Gaussian-integer and low-order cases: Jiang and Sun, [arXiv:2504.12242](https://arxiv.org/abs/2504.12242) (k = 1, Z[√d]); Kalinin, *Funct. Approx.* 74(2), 2026 (Z[i]); and the all-k Gaussian-integer result in rbajaj5's GaussianWolstenholmeCitationNetwork.md (Theorem 2).

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (Lean 4), about 10 GB of disk for Mathlib, and a network connection for the first Mathlib cache download.

```bash
lake exe cache get && lake build
```

The default target builds `Proof.lean` (the proof) and `StatementCheck.lean` (see Layout) and prints the axiom lists. The proof is large, so on a shared machine limit CPU and memory, for example `nice -n 15 env LEAN_NUM_THREADS=2 lake build`. `Statement.lean` contains `sorry` on purpose (it is the bare problem statement), so it is a separate, non-default library: `lake build CalderonStatementOnly`.

This project is pinned to Lean `v4.36.0-rc1` (`lean-toolchain`) and to Mathlib commit `625d8914199bc567cca9b91f90e8e5afafa5ae51` (the `v4.36.0-rc1` tag), recorded in `lakefile.toml` and `lake-manifest.json`. The lakefile sets `maxSynthPendingDepth = 3`, which the proof was developed with.

Expected output: only the three standard axioms, and no `sorry`, `admit`, `native_decide` or custom axioms.

```text
'CalderonQuad64.full_result' depends on axioms: [propext, Classical.choice, Quot.sound]
'panel_full_check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A clean build of exactly this tree (Mathlib from the official cache, Lean v4.36.0-rc1) succeeded on 2026-12-13 and printed the lines above.

## Layout

- `Statement.lean` is the bare problem statement (`CalderonQuad64.Conj`), with the theorem left as `sorry`.
- `Proof.lean` is the complete proof, `CalderonQuad64.full_result : CalderonQuad64.Conj`. It is byte-for-byte the checked file (sha256 `1692d40ef1390db21a19e63534279c8c7bd7a19afc1bb500db179f990cae15b5`) and repeats the statement's definitions verbatim.
- `StatementCheck.lean` re-types the statement verbatim (a copy of the definitions of `Statement.lean`, namespace `PanelRef`) and proves `panel_full_check : PanelRef.Conj` from `CalderonQuad64.full_result`. It typechecks only if the proved theorem is definitionally the stated one, so the proof cannot have drifted from the statement.

## License

Apache License 2.0, the same license as Mathlib. See `LICENSE`.
