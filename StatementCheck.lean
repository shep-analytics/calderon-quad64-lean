import Mathlib
import Proof

/-! Statement check. Everything from the namespace PanelRef on is the verbatim problem statement plus a theorem
    deriving it from the proof in Proof.lean. It typechecks only if the proved theorem is definitionally the statement. -/

/-! REFERENCE STATEMENT (appended by the checking pipeline). Verbatim copy of Statement.lean (definitions and Conj). -/
namespace PanelRef

open Finset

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

end PanelRef

theorem panel_full_check : PanelRef.Conj := by unfold PanelRef.Conj; exact @CalderonQuad64.full_result

#print axioms CalderonQuad64.full_result
#print axioms panel_full_check
