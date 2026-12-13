import Mathlib
/-! Calderón Conjecture 6.4 extended to ALL quadratic orders (imaginary and real):
p-adic stabilisation (Ljunggren–Jacobsthal type) of rectangular binomial coefficients.

Source: K. Calderón, "Ljunggren–Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial
Coefficients", arXiv:2608.00347v1 (31 Jul 2026). Section 6.1 states Conjecture 6.4 only for imaginary quadratic
orders (Δ = T² − 4N < 0, eq. (6.1)). This target drops the sign condition: it asks for the same congruence over
every order ℤ[ω], ω² − Tω + N = 0, whose discriminant Δ is not a perfect square (so ℚ(ω) is a quadratic field),
including real quadratic orders.
Setting: p a prime with p > 5 and Δ a non-residue mod p (so p is unramified and inert; then ℤ[ω]/(p) ≅ F_{p²}).
For A ≥ C ≥ 1, B ≥ D ≥ 1,
  R_ω(A,B;C,D) = ∏_{n=0}^{C−1} ∏_{m=0}^{D−1} (A + Bω − (n + mω))  /  ∏_{n=1}^{C} ∏_{m=1}^{D} (n + mω).
Claim: for every k ≥ 1,
  R_ω(p^k A, p^k B; p^k C, p^k D) ≡ R_ω(p^{k−1} A, p^{k−1} B; p^{k−1} C, p^{k−1} D)  (mod p^{3k} ℤ_p[ω]).
Why Δ not a square: if Δ = s² then n + mω has norm zero for some lattice point (e.g. T = 2, N = 1, z = 1 − ω),
so the denominator can vanish and R is not well defined. If Δ is a non-residue mod p then Δ is not a square in ℤ.

Relation to earlier panel results (copy lemmas, never import, do not edit those folders):
- calderon-conj63 (Conj 6.3): the Lean proof's internal theorem r1_conj_gt3 holds for every prime p > 3 with Δ a
  non-residue mod p, with NO sign condition on Δ (see calderon-conj63/attempts/claude/notes.md).
- calderon-conj64 (Conj 6.4, imaginary orders): attempts/codex/FULL_PROOF.lean. Its internal r1b_congruence assumes
  Δ < 0; the hypothesis is used to show the denominator norm is nonzero (r1b_den_unit, r1b_inv), which for real
  orders must be replaced by "Δ is not a square".
- calderon-conj65 (Conj 6.5): attempts/codex/FULL_PROOF.lean, same Δ < 0 usage.

Formalization (Math Proofs, 2026-12-12): identical to calderon-conj64/Statement.lean except that the hypothesis
T² − 4N < 0 is replaced by ¬ IsSquare (T² − 4N) in ℤ.
Numerics (Math Proofs 2026-12-12, research/quad64_check.py, exact rationals): real quadratic orders (T,N) in
{(3,−1),(2,−1),(1,−1),(4,−2),(5,1),(3,−5)}, inert p in {5,7,11,13}, k = 1 and k = 2 (k = 2 for p ≤ 7), six
(A,B,C,D): 114 instances, 0 violations, valuation exactly 3k when the difference is nonzero. p = 5 with imaginary
orders (0,2),(1,3),(0,3),(1,2),(2,7): 36 instances, 0 violations (outside the stated range p > 5).
-/

open Finset

namespace CalderonQuad64

/-- Product in ℚ(ω) on coordinate pairs, ω² = T ω − N. -/
def mul (T N : ℤ) (u v : ℚ × ℚ) : ℚ × ℚ :=
  (u.1 * v.1 - N * (u.2 * v.2), u.1 * v.2 + u.2 * v.1 + T * (u.2 * v.2))

/-- Inverse in ℚ(ω): ((a + T b) − b ω) / (a² + T a b + N b²). -/
def inv (T N : ℤ) (u : ℚ × ℚ) : ℚ × ℚ :=
  ((u.1 + T * u.2) / (u.1 ^ 2 + T * u.1 * u.2 + N * u.2 ^ 2), (-u.2) / (u.1 ^ 2 + T * u.1 * u.2 + N * u.2 ^ 2))

/-- Left-to-right product of a list in ℚ(ω). -/
def prodList (T N : ℤ) (l : List (ℚ × ℚ)) : ℚ × ℚ := l.foldl (mul T N) (1, 0)

/-- Numerator ∏_{n<C} ∏_{m<D} (A + Bω − (n + mω)). -/
def numR (T N : ℤ) (A B C D : ℕ) : ℚ × ℚ :=
  prodList T N ((List.range C).flatMap fun n => (List.range D).map fun m =>
    (((A : ℤ) - n : ℤ), ((B : ℤ) - m : ℤ)))

/-- Denominator ∏_{n=1}^{C} ∏_{m=1}^{D} (n + mω). -/
def denR (T N : ℤ) (C D : ℕ) : ℚ × ℚ :=
  prodList T N ((List.range C).flatMap fun n => (List.range D).map fun m =>
    (((n + 1 : ℕ) : ℚ), ((m + 1 : ℕ) : ℚ)))

/-- The rectangular coefficient R_ω(A,B;C,D). -/
def R (T N : ℤ) (A B C D : ℕ) : ℚ × ℚ := mul T N (numR T N A B C D) (inv T N (denR T N C D))

/-- `q ∈ p^m ℤ_(p)` for a rational `q`: zero or p-adic valuation at least m. -/
def PDvd (p m : ℕ) (q : ℚ) : Prop := q = 0 ∨ (m : ℤ) ≤ padicValRat p q

/-- Calderón Conjecture 6.4 for every quadratic order (imaginary or real) with non-square discriminant. -/
def Conj : Prop :=
  ∀ (T N : ℤ) (p : ℕ), p.Prime → 5 < p → ¬ IsSquare (T ^ 2 - 4 * N) →
    ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p) →
    ∀ k A B C D : ℕ, 1 ≤ k → 1 ≤ C → C ≤ A → 1 ≤ D → D ≤ B →
      PDvd p (3 * k) ((R T N (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)).1
          - (R T N (p ^ (k - 1) * A) (p ^ (k - 1) * B) (p ^ (k - 1) * C) (p ^ (k - 1) * D)).1) ∧
      PDvd p (3 * k) ((R T N (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)).2
          - (R T N (p ^ (k - 1) * A) (p ^ (k - 1) * B) (p ^ (k - 1) * C) (p ^ (k - 1) * D)).2)

/-- The conjecture. -/
theorem main : Conj := by
  sorry

end CalderonQuad64
