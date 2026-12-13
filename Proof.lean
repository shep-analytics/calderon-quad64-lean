import Mathlib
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

/-- Q(w) as a commutative ring: Mathlib's QuadraticAlgebra with w^2 = -N + T w. -/
abbrev K (T N : ℤ) := QuadraticAlgebra ℚ (-(N : ℚ)) (T : ℚ)
def toK (T N : ℤ) (u : ℚ × ℚ) : K T N := ⟨u.1, u.2⟩
def ofK {T N : ℤ} (x : K T N) : ℚ × ℚ := (x.re, x.im)
def zK (T N : ℤ) (z : ℤ × ℤ) : K T N := ⟨(z.1 : ℚ), (z.2 : ℚ)⟩
def nrm (T N : ℤ) (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + T * z.1 * z.2 + N * z.2 ^ 2
def PI (p m : ℕ) (q : ℚ) : Prop := ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (p : ℚ) ^ m * a / b      -- q ∈ p^m Z_(p)
def PIK (p m : ℕ) {T N : ℤ} (x : K T N) : Prop := PI p m x.re ∧ PI p m x.im                -- x ∈ p^m Z_(p)[w]
def block (p k : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) ((p : ℤ) ^ k)) ×ˢ (Icc (1 : ℤ) ((p : ℤ) ^ k))).filter
    (fun z => ¬ ((p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2))
def box (X0 X1 Y0 Y1 : ℤ) : Finset (ℤ × ℤ) := Ioc X0 X1 ×ˢ Ioc Y0 Y1
def Pbox (T N : ℤ) (S : Finset (ℤ × ℤ)) : K T N := ∏ z ∈ S, zK T N z
/-- Product over the unit block translated by p^k * t. -/
def blockProd (T N : ℤ) (p k : ℕ) (t : ℤ × ℤ) : K T N :=
  ∏ z ∈ block p k, zK T N (z.1 + (p : ℤ) ^ k * t.1, z.2 + (p : ℤ) ^ k * t.2)

end CalderonQuad64

/- Reciprocal sums from the proved Conjecture 6.3. The two final estimates retain PI witnesses before conversion to valuations. -/
namespace CalderonQuad64.C63


/-- Product in ℚ(ω) on coordinate pairs, ω² = T ω − N. -/
def mul (T N : ℤ) (u v : ℚ × ℚ) : ℚ × ℚ :=
  (u.1 * v.1 - N * (u.2 * v.2), u.1 * v.2 + u.2 * v.1 + T * (u.2 * v.2))

/-- Natural power in ℚ(ω) on coordinate pairs. -/
def powQ (T N : ℤ) (u : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | r + 1 => mul T N (powQ T N u r) u

/-- Norm N(x + yω) = x² + T x y + N y². -/
def normZ (T N x y : ℤ) : ℤ := x ^ 2 + T * x * y + N * y ^ 2

/-- Inverse of x + yω in ℚ(ω): ((x + T y) − y ω) / norm. -/
def invZ (T N x y : ℤ) : ℚ × ℚ :=
  (((x + T * y : ℤ) : ℚ) / (normZ T N x y : ℚ), ((-y : ℤ) : ℚ) / (normZ T N x y : ℚ))

/-- The block U_{ω,k} = { (x, y) : 1 ≤ x, y ≤ p^k, not both divisible by p }. -/
def block (p k : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) ((p : ℤ) ^ k)) ×ˢ (Icc (1 : ℤ) ((p : ℤ) ^ k))).filter
    (fun z => ¬ ((p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2))

/-- H_{r,ω}(k) = Σ_{z ∈ U_{ω,k}} z^{−r}, as a coordinate pair over ℚ. -/
def H (T N : ℤ) (p k r : ℕ) : ℚ × ℚ :=
  ∑ z ∈ block p k, powQ T N (invZ T N z.1 z.2) r

/-- `q ∈ p^m ℤ_(p)` for a rational `q`: zero or p-adic valuation at least m. -/
def PDvd (p m : ℕ) (q : ℚ) : Prop := q = 0 ∨ (m : ℤ) ≤ padicValRat p q

/-! ### Shared prelude (round 1) -/

def PI (p m : ℕ) (q : ℚ) : Prop := ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (p : ℚ) ^ m * a / b
def PI2 (p m : ℕ) (u : ℚ × ℚ) : Prop := PI p m u.1 ∧ PI p m u.2
def emb (z : ℤ × ℤ) : ℚ × ℚ := ((z.1 : ℚ), (z.2 : ℚ))
def sc (c : ℚ) (u : ℚ × ℚ) : ℚ × ℚ := (c * u.1, c * u.2)
def nrm (T N : ℤ) (z : ℤ × ℤ) : ℤ := normZ T N z.1 z.2
def zinv (T N : ℤ) (z : ℤ × ℤ) : ℚ × ℚ := invZ T N z.1 z.2
def rho (g q x : ℤ) : ℤ := (g * x - 1) % q + 1
def rho2 (g q : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (rho g q z.1, rho g q z.2)

/-! ### Part A: the residue map `rho` -/

theorem r1_rho_mem {g q x : ℤ} (hq : 0 < q) : 1 ≤ rho g q x ∧ rho g q x ≤ q := by
  have h1 := Int.emod_nonneg (g * x - 1) hq.ne'
  have h2 := Int.emod_lt_of_pos (g * x - 1) hq
  unfold rho
  constructor <;> omega

theorem r1_rho_cong (g q x : ℤ) : ∃ d : ℤ, rho g q x = g * x + q * d := by
  refine ⟨-((g * x - 1) / q), ?_⟩
  unfold rho
  rw [Int.emod_def]
  ring

theorem r1_pow_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : (0 : ℤ) < (p : ℤ) ^ k := by
  have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  positivity

theorem r1_dvd_pow {p : ℕ} {k : ℕ} (hk : 1 ≤ k) : (p : ℤ) ∣ (p : ℤ) ^ k :=
  dvd_pow_self _ (by omega)

theorem r1_rho_dvd_iff {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) (x : ℤ) :
    (p : ℤ) ∣ rho g ((p : ℤ) ^ k) x ↔ (p : ℤ) ∣ x := by
  obtain ⟨d, hd⟩ := r1_rho_cong g ((p : ℤ) ^ k) x
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq : (p : ℤ) ∣ (p : ℤ) ^ k * d := Dvd.dvd.mul_right (r1_dvd_pow hk) d
  rw [hd, dvd_add_left hq]
  constructor
  · intro h
    rcases hpp.dvd_or_dvd h with h | h
    · exact absurd h hg
    · exact h
  · intro h
    exact Dvd.dvd.mul_left h g

theorem r1_rho_injOn {p : ℕ} (hp : p.Prime) (k : ℕ) {g : ℤ} (hg : ¬ (p : ℤ) ∣ g) :
    Set.InjOn (rho g ((p : ℤ) ^ k)) (Set.Icc 1 ((p : ℤ) ^ k)) := by
  intro x hx x' hx' h
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime ((p : ℤ) ^ k) g :=
    ((Prime.coprime_iff_not_dvd hpp).mpr hg).pow_left
  obtain ⟨d, hd⟩ := r1_rho_cong g ((p : ℤ) ^ k) x
  obtain ⟨d', hd'⟩ := r1_rho_cong g ((p : ℤ) ^ k) x'
  have h1 : (p : ℤ) ^ k ∣ g * (x - x') := by
    refine ⟨d' - d, ?_⟩
    have : g * x + (p : ℤ) ^ k * d = g * x' + (p : ℤ) ^ k * d' := by rw [← hd, ← hd', h]
    linear_combination this
  have h2 : (p : ℤ) ^ k ∣ x - x' := hcop.dvd_of_dvd_mul_left h1
  have h3 : x - x' = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h2
    have := hx.1; have := hx.2; have := hx'.1; have := hx'.2
    rw [abs_lt]; constructor <;> omega
  omega

theorem r1_rho_top_q {g q : ℤ} (hq : 0 < q) : rho g q q = q := by
  unfold rho
  have : g * q - 1 = (q - 1) + q * (g - 1) := by ring
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

theorem r1_rho_top {p : ℕ} (hp : p.Prime) (k : ℕ) (g : ℤ) :
    rho g ((p : ℤ) ^ k) ((p : ℤ) ^ k) = (p : ℤ) ^ k :=
  r1_rho_top_q (r1_pow_pos hp k)

/-! ### Part B: `rho2` permutes the block, its top row and its top column -/

def rowS (p k : ℕ) : Finset (ℤ × ℤ) := (block p k).filter (fun z => z.1 = (p : ℤ) ^ k)
def colS (p k : ℕ) : Finset (ℤ × ℤ) := (block p k).filter (fun z => z.2 = (p : ℤ) ^ k)

theorem r1_mem_block {p k : ℕ} {z : ℤ × ℤ} :
    z ∈ block p k ↔ ((1 ≤ z.1 ∧ z.1 ≤ (p : ℤ) ^ k) ∧ (1 ≤ z.2 ∧ z.2 ≤ (p : ℤ) ^ k)) ∧
      ¬ ((p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2) := by
  simp [block, mem_filter, mem_product, mem_Icc]

theorem r1_rho2_block {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) :
    (∀ z ∈ block p k, rho2 g ((p : ℤ) ^ k) z ∈ block p k) ∧
      Set.InjOn (rho2 g ((p : ℤ) ^ k)) (block p k) := by
  constructor
  · intro z hz
    rw [r1_mem_block] at hz ⊢
    refine ⟨⟨r1_rho_mem (r1_pow_pos hp k), r1_rho_mem (r1_pow_pos hp k)⟩, ?_⟩
    show ¬ ((p : ℤ) ∣ rho g ((p : ℤ) ^ k) z.1 ∧ (p : ℤ) ∣ rho g ((p : ℤ) ^ k) z.2)
    rw [r1_rho_dvd_iff hp hk hg, r1_rho_dvd_iff hp hk hg]
    exact hz.2
  · intro z hz z' hz' h
    have hz1 := r1_mem_block.mp (Finset.mem_coe.mp hz)
    have hz1' := r1_mem_block.mp (Finset.mem_coe.mp hz')
    have ha : rho g ((p : ℤ) ^ k) z.1 = rho g ((p : ℤ) ^ k) z'.1 := congrArg Prod.fst h
    have hb : rho g ((p : ℤ) ^ k) z.2 = rho g ((p : ℤ) ^ k) z'.2 := congrArg Prod.snd h
    exact Prod.ext (r1_rho_injOn hp k hg hz1.1.1 hz1'.1.1 ha)
      (r1_rho_injOn hp k hg hz1.1.2 hz1'.1.2 hb)

theorem r1_rho2_row {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) :
    (∀ z ∈ rowS p k, rho2 g ((p : ℤ) ^ k) z ∈ rowS p k) ∧
      Set.InjOn (rho2 g ((p : ℤ) ^ k)) (rowS p k) := by
  have hB := r1_rho2_block hp hk hg
  constructor
  · intro z hz
    rw [rowS, mem_filter] at hz ⊢
    refine ⟨hB.1 z hz.1, ?_⟩
    show rho g ((p : ℤ) ^ k) z.1 = (p : ℤ) ^ k
    rw [hz.2]; exact r1_rho_top hp k g
  · exact hB.2.mono (by intro z hz; exact Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp hz)).1)

theorem r1_rho2_col {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) :
    (∀ z ∈ colS p k, rho2 g ((p : ℤ) ^ k) z ∈ colS p k) ∧
      Set.InjOn (rho2 g ((p : ℤ) ^ k)) (colS p k) := by
  have hB := r1_rho2_block hp hk hg
  constructor
  · intro z hz
    rw [colS, mem_filter] at hz ⊢
    refine ⟨hB.1 z hz.1, ?_⟩
    show rho g ((p : ℤ) ^ k) z.2 = (p : ℤ) ^ k
    rw [hz.2]; exact r1_rho_top hp k g
  · exact hB.2.mono (by intro z hz; exact Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp hz)).1)

theorem r1_rho2_cong (g q : ℤ) (z : ℤ × ℤ) :
    ∃ d : ℤ × ℤ, rho2 g q z = (g * z.1 + q * d.1, g * z.2 + q * d.2) := by
  obtain ⟨d1, h1⟩ := r1_rho_cong g q z.1
  obtain ⟨d2, h2⟩ := r1_rho_cong g q z.2
  exact ⟨(d1, d2), by simp only [rho2, h1, h2]⟩

/-- A self-map of a finset that is injective on it permutes it, so sums are invariant. -/
theorem r1_sum_perm {α M : Type*} [DecidableEq α] [AddCommMonoid M] (S : Finset α) (σ : α → α)
    (hmap : ∀ z ∈ S, σ z ∈ S) (hinj : Set.InjOn σ S) (f : α → M) :
    ∑ z ∈ S, f (σ z) = ∑ z ∈ S, f z := by
  have himg : S.image σ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      exact hmap z hz
    · rw [card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [sum_image hinj]

theorem r1_block_sum_perm {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ → M) :
    ∑ z ∈ block p k, f (rho2 g ((p : ℤ) ^ k) z) = ∑ z ∈ block p k, f z :=
  r1_sum_perm _ _ (r1_rho2_block hp hk hg).1 (r1_rho2_block hp hk hg).2 f

theorem r1_row_sum_perm {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ → M) :
    ∑ z ∈ rowS p k, f (rho2 g ((p : ℤ) ^ k) z) = ∑ z ∈ rowS p k, f z :=
  r1_sum_perm _ _ (r1_rho2_row hp hk hg).1 (r1_rho2_row hp hk hg).2 f

theorem r1_col_sum_perm {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ → M) :
    ∑ z ∈ colS p k, f (rho2 g ((p : ℤ) ^ k) z) = ∑ z ∈ colS p k, f z :=
  r1_sum_perm _ _ (r1_rho2_col hp hk hg).1 (r1_rho2_col hp hk hg).2 f

/-! ### Part C: the case g = -1 (the involution z ↦ -z mod q on the block) -/

theorem r1_rho_neg_q {q x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ q) :
    rho (-1) q x = -x + q * (if x = q then 2 else 1) := by
  unfold rho
  split_ifs with h
  · subst h
    have : -1 * x - 1 = (x - 1) + x * (-2) := by ring
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  · have : -1 * x - 1 = (q - x - 1) + q * (-1) := by ring
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    ring

theorem r1_rho_neg {p k : ℕ} (x : ℤ) (hx : x ∈ Icc 1 ((p : ℤ) ^ k)) :
    rho (-1) ((p : ℤ) ^ k) x = -x + (p : ℤ) ^ k * (if x = (p : ℤ) ^ k then 2 else 1) :=
  r1_rho_neg_q (mem_Icc.mp hx).1 (mem_Icc.mp hx).2

theorem r1_rho_neg_top_q {q x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ q) : rho (-1) q x = q ↔ x = q := by
  rw [r1_rho_neg_q h1 h2]
  split_ifs with h
  · subst h; constructor <;> intro _ <;> [rfl; ring]
  · constructor
    · intro h'; exfalso; linarith
    · intro h'; exact absurd h' h

theorem r1_rho2_neg_top {p k : ℕ} (z : ℤ × ℤ) (hz : z ∈ block p k) :
    ((rho2 (-1) ((p : ℤ) ^ k) z).1 = (p : ℤ) ^ k ↔ z.1 = (p : ℤ) ^ k) ∧
      ((rho2 (-1) ((p : ℤ) ^ k) z).2 = (p : ℤ) ^ k ↔ z.2 = (p : ℤ) ^ k) := by
  have h := r1_mem_block.mp hz
  exact ⟨r1_rho_neg_top_q h.1.1.1 h.1.1.2, r1_rho_neg_top_q h.1.2.1 h.1.2.2⟩

/-- `rho2 (-1) q` in the exact second-order shape used by (H1):
`σ z = -z + q d(z)` with `d(z) = (1 + [x = q], 1 + [y = q])`. -/
theorem r1_rho2_neg {p k : ℕ} (z : ℤ × ℤ) (hz : z ∈ block p k) :
    rho2 (-1) ((p : ℤ) ^ k) z =
      (-z.1 + (p : ℤ) ^ k * (if z.1 = (p : ℤ) ^ k then 2 else 1),
       -z.2 + (p : ℤ) ^ k * (if z.2 = (p : ℤ) ^ k then 2 else 1)) := by
  have h := r1_mem_block.mp hz
  exact Prod.ext (r1_rho_neg_q h.1.1.1 h.1.1.2) (r1_rho_neg_q h.1.2.1 h.1.2.2)

/-! ### Part D (stretch): the r = 2 half of the conjecture, `H_2(k) ∈ p^k ℤ_(p)[ω]` -/

/-- Integer numerators of `(x + yω)^(-2) = (sqA + sqB ω) / norm^2`. -/
def sqA (T N x y : ℤ) : ℤ := (x + T * y) ^ 2 - N * y ^ 2
def sqB (T N x y : ℤ) : ℤ := -(2 * (x + T * y) * y) + T * y ^ 2

theorem r1_powQ_two (T N x y : ℤ) :
    powQ T N (invZ T N x y) 2 =
      ((sqA T N x y : ℚ) / (normZ T N x y : ℚ) ^ 2, (sqB T N x y : ℚ) / (normZ T N x y : ℚ) ^ 2) := by
  simp only [powQ, mul, invZ, sqA, sqB]
  by_cases h : (normZ T N x y : ℚ) = 0
  · simp [h]
  · refine Prod.ext ?_ ?_ <;> (push_cast; field_simp; ring)

/-- Inertness: the norm of `x + yω` is prime to `p` unless `p` divides both coordinates. -/
theorem r1_norm_not_dvd {T N : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) {x y : ℤ}
    (hxy : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) : ¬ (p : ℤ) ∣ normZ T N x y := by
  have : Fact p.Prime := Fact.mk hp
  intro hd
  have h : ((x : ZMod p)) ^ 2 + (T : ZMod p) * x * y + (N : ZMod p) * (y : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (normZ T N x y) p).mpr hd
    rw [normZ] at this
    push_cast at this
    exact this
  by_cases hy : (y : ZMod p) = 0
  · have hx : (x : ZMod p) = 0 := by
      rw [hy] at h
      simpa using h
    exact hxy ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx,
      (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩
  · apply hin
    refine ⟨(2 * (x : ZMod p) + T * y) / y, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
    push_cast
    linear_combination (-4) * h

theorem r1_cast_ne_zero {p : ℕ} {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
  intro h0
  apply hb
  have : b = 0 := by exact_mod_cast h0
  rw [this]
  exact dvd_zero _

theorem r1_PI_zero {p : ℕ} (hp : p.Prime) (m : ℕ) : PI p m 0 :=
  ⟨0, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp⟩

theorem r1_PI_add {p : ℕ} (hp : p.Prime) {m : ℕ} {a b : ℚ} (ha : PI p m a) (hb : PI p m b) :
    PI p m (a + b) := by
  obtain ⟨a1, b1, h1, rfl⟩ := ha
  obtain ⟨a2, b2, h2, rfl⟩ := hb
  have hpp := Nat.prime_iff_prime_int.mp hp
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, fun h => (hpp.dvd_or_dvd h).elim h1 h2, ?_⟩
  have := r1_cast_ne_zero h1
  have := r1_cast_ne_zero h2
  push_cast
  field_simp

theorem r1_PI_sum {p : ℕ} (hp : p.Prime) {m : ℕ} {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ S, PI p m (f i)) : PI p m (∑ i ∈ S, f i) :=
  Finset.sum_induction f (PI p m) (fun _ _ => r1_PI_add hp) (r1_PI_zero hp m) h

/-- Cancel an integer factor prime to `p`. -/
theorem r1_PI_cancel {p : ℕ} (hp : p.Prime) {m : ℕ} {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {s : ℚ}
    (h : PI p m ((c : ℚ) * s)) : PI p m s := by
  obtain ⟨a, b, hb, e⟩ := h
  have hpp := Nat.prime_iff_prime_int.mp hp
  refine ⟨a, b * c, fun h => (hpp.dvd_or_dvd h).elim hb hc, ?_⟩
  have hc0 := r1_cast_ne_zero hc
  have hb0 := r1_cast_ne_zero hb
  push_cast
  rw [eq_div_iff (mul_ne_zero hb0 hc0)]
  rw [eq_div_iff hb0] at e
  linear_combination e

/-- Bridge: `PI p m q` implies `PDvd p m q`. -/
theorem r1_PI_PDvd {p : ℕ} (hp : p.Prime) {m : ℕ} {q : ℚ} (h : PI p m q) : PDvd p m q := by
  obtain ⟨a, b, hb, rfl⟩ := h
  have : Fact p.Prime := Fact.mk hp
  by_cases ha : a = 0
  · left; simp [ha]
  · right
    have hb0 : (b : ℚ) ≠ 0 := r1_cast_ne_zero hb
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hp0) ha0) hb0,
      padicValRat.mul (pow_ne_zero _ hp0) ha0, padicValRat.pow, padicValRat.self hp.one_lt,
      padicValRat.of_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    have : (0 : ℤ) ≤ (padicValInt p a : ℤ) := Int.natCast_nonneg _
    push_cast
    linarith

/-- (S1) for r = 2, cleared of denominators: if `z' ≡ g z (mod q)` then
`g² · num(z') · norm(z)² ≡ num(z) · norm(z')² (mod q)` for both numerators. -/
theorem r1_sq_shift (T N g q x y x' y' : ℤ) (hx : x' ≡ g * x [ZMOD q]) (hy : y' ≡ g * y [ZMOD q]) :
    (q ∣ g ^ 2 * sqA T N x' y' * normZ T N x y ^ 2 - sqA T N x y * normZ T N x' y' ^ 2) ∧
    (q ∣ g ^ 2 * sqB T N x' y' * normZ T N x y ^ 2 - sqB T N x y * normZ T N x' y' ^ 2) := by
  have hn : normZ T N x' y' ≡ normZ T N (g * x) (g * y) [ZMOD q] :=
    ((hx.pow 2).add ((hx.mul_left T).mul hy)).add ((hy.pow 2).mul_left N)
  have hA : sqA T N x' y' ≡ sqA T N (g * x) (g * y) [ZMOD q] :=
    ((hx.add (hy.mul_left T)).pow 2).sub ((hy.pow 2).mul_left N)
  have hB : sqB T N x' y' ≡ sqB T N (g * x) (g * y) [ZMOD q] :=
    ((((hx.add (hy.mul_left T)).mul_left 2).mul hy).neg).add ((hy.pow 2).mul_left T)
  constructor
  · have h1 : sqA T N x y * normZ T N x' y' ^ 2 ≡ sqA T N x y * normZ T N (g * x) (g * y) ^ 2 [ZMOD q] :=
      (hn.pow 2).mul_left _
    have h2 : g ^ 2 * sqA T N x' y' * normZ T N x y ^ 2 ≡
        g ^ 2 * sqA T N (g * x) (g * y) * normZ T N x y ^ 2 [ZMOD q] := (hA.mul_left _).mul_right _
    have e : sqA T N x y * normZ T N (g * x) (g * y) ^ 2 =
        g ^ 2 * sqA T N (g * x) (g * y) * normZ T N x y ^ 2 := by
      simp only [sqA, normZ]; ring
    rw [e] at h1
    exact (h1.trans h2.symm).dvd
  · have h1 : sqB T N x y * normZ T N x' y' ^ 2 ≡ sqB T N x y * normZ T N (g * x) (g * y) ^ 2 [ZMOD q] :=
      (hn.pow 2).mul_left _
    have h2 : g ^ 2 * sqB T N x' y' * normZ T N x y ^ 2 ≡
        g ^ 2 * sqB T N (g * x) (g * y) * normZ T N x y ^ 2 [ZMOD q] := (hB.mul_left _).mul_right _
    have e : sqB T N x y * normZ T N (g * x) (g * y) ^ 2 =
        g ^ 2 * sqB T N (g * x) (g * y) * normZ T N x y ^ 2 := by
      simp only [sqB, normZ]; ring
    rw [e] at h1
    exact (h1.trans h2.symm).dvd

theorem r1_PI_frac {p : ℕ} (hp : p.Prime) {m : ℕ} {A A' n n' c g : ℤ} (hn : ¬ (p : ℤ) ∣ n)
    (hn' : ¬ (p : ℤ) ∣ n') (h : g ^ 2 * A' * n ^ 2 - A * n' ^ 2 = (p : ℤ) ^ m * c) :
    PI p m ((g : ℚ) ^ 2 * ((A' : ℚ) / (n' : ℚ) ^ 2) - (A : ℚ) / (n : ℚ) ^ 2) := by
  have hpp := Nat.prime_iff_prime_int.mp hp
  refine ⟨c, n ^ 2 * n' ^ 2,
    fun h => (hpp.dvd_or_dvd h).elim (fun h => hn (hpp.dvd_of_dvd_pow h))
      (fun h => hn' (hpp.dvd_of_dvd_pow h)), ?_⟩
  have hQ : (g : ℚ) ^ 2 * A' * n ^ 2 - A * n' ^ 2 = (p : ℚ) ^ m * c := by exact_mod_cast h
  have h0 := r1_cast_ne_zero hn
  have h0' := r1_cast_ne_zero hn'
  push_cast
  rw [← hQ]
  field_simp

/-- (V) on the block: if `g² F(σ z) − F(z) ∈ p^k ℤ_(p)` pointwise for `σ = rho2 g q`, and
`g² − 1 = c` is prime to `p`, then `Σ_block F ∈ p^k ℤ_(p)`. -/
theorem r1_block_vanish {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g c : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) (hc : ¬ (p : ℤ) ∣ c) (hgc : g ^ 2 - 1 = c) (F : ℤ × ℤ → ℚ)
    (key : ∀ z ∈ block p k, PI p k ((g : ℚ) ^ 2 * F (rho2 g ((p : ℤ) ^ k) z) - F z)) :
    PI p k (∑ z ∈ block p k, F z) := by
  have hs := r1_PI_sum hp (block p k) _ key
  rw [sum_sub_distrib, ← mul_sum, r1_block_sum_perm hp hk hg F] at hs
  apply r1_PI_cancel hp hc
  have hQ : (g : ℚ) ^ 2 - 1 = c := by exact_mod_cast hgc
  rw [← hQ]
  convert hs using 1
  ring

/-- The r = 2 half of Calderón's Conjecture 6.3 (valid already for p > 3; Δ < 0 is not needed). -/
theorem r1_H2 (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (k : ℕ) (hk : 1 ≤ k) :
    PI p k (H T N p k 2).1 ∧ PI p k (H T N p k 2).2 := by
  have h3z : (3 : ℤ) < (p : ℤ) := by exact_mod_cast h3
  have hg : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  have hc : ¬ (p : ℤ) ∣ 3 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  have key : ∀ z ∈ block p k,
      PI p k (((2 : ℤ) : ℚ) ^ 2 *
          (powQ T N (invZ T N (rho2 2 ((p : ℤ) ^ k) z).1 (rho2 2 ((p : ℤ) ^ k) z).2) 2).1 -
          (powQ T N (invZ T N z.1 z.2) 2).1) ∧
      PI p k (((2 : ℤ) : ℚ) ^ 2 *
          (powQ T N (invZ T N (rho2 2 ((p : ℤ) ^ k) z).1 (rho2 2 ((p : ℤ) ^ k) z).2) 2).2 -
          (powQ T N (invZ T N z.1 z.2) 2).2) := by
    intro z hz
    have hz' := (r1_rho2_block hp hk hg).1 z hz
    have hn := r1_norm_not_dvd hp hin (r1_mem_block.mp hz).2
    have hn' := r1_norm_not_dvd hp hin (r1_mem_block.mp hz').2
    obtain ⟨d1, e1⟩ := r1_rho_cong 2 ((p : ℤ) ^ k) z.1
    obtain ⟨d2, e2⟩ := r1_rho_cong 2 ((p : ℤ) ^ k) z.2
    have hx : (rho2 2 ((p : ℤ) ^ k) z).1 ≡ 2 * z.1 [ZMOD (p : ℤ) ^ k] := by
      show rho 2 ((p : ℤ) ^ k) z.1 ≡ 2 * z.1 [ZMOD (p : ℤ) ^ k]
      rw [e1]
      exact Int.modEq_iff_dvd.mpr ⟨-d1, by ring⟩
    have hy : (rho2 2 ((p : ℤ) ^ k) z).2 ≡ 2 * z.2 [ZMOD (p : ℤ) ^ k] := by
      show rho 2 ((p : ℤ) ^ k) z.2 ≡ 2 * z.2 [ZMOD (p : ℤ) ^ k]
      rw [e2]
      exact Int.modEq_iff_dvd.mpr ⟨-d2, by ring⟩
    obtain ⟨⟨cA, hA⟩, ⟨cB, hB⟩⟩ := r1_sq_shift T N 2 ((p : ℤ) ^ k) z.1 z.2 _ _ hx hy
    rw [r1_powQ_two, r1_powQ_two]
    exact ⟨r1_PI_frac hp hn hn' hA, r1_PI_frac hp hn hn' hB⟩
  have h1 := r1_block_vanish hp hk hg hc (by norm_num)
    (fun z => (powQ T N (invZ T N z.1 z.2) 2).1) (fun z hz => (key z hz).1)
  have h2 := r1_block_vanish hp hk hg hc (by norm_num)
    (fun z => (powQ T N (invZ T N z.1 z.2) 2).2) (fun z hz => (key z hz).2)
  constructor
  · have : (H T N p k 2).1 = ∑ z ∈ block p k, (powQ T N (invZ T N z.1 z.2) 2).1 := by
      rw [H, Prod.fst_sum]
    rw [this]
    exact h1
  · have : (H T N p k 2).2 = ∑ z ∈ block p k, (powQ T N (invZ T N z.1 z.2) 2).2 := by
      rw [H, Prod.snd_sum]
    rw [this]
    exact h2

/-! ### Part E: the r = 1 half, `H_1(k) ∈ p^(2k) ℤ_(p)[ω]`, and the full conjecture -/

/-- Polar form of the norm: `norm(z + d) = norm z + norm d + Bf z d`. -/
def Bf (T N x y d1 d2 : ℤ) : ℤ := 2 * x * d1 + T * (x * d2 + y * d1) + 2 * N * y * d2

/-- Numerator of the first-order term of `L(z')/norm(z') + L(z)/norm(z)` for `z' = -z + q d`,
`L = l1 x + l2 y`. Quadratic in `z`, linear in `d`. -/
def Gnum (l1 l2 T N x y d1 d2 : ℤ) : ℤ :=
  (l1 * d1 + l2 * d2) * normZ T N x y - (l1 * x + l2 * y) * Bf T N x y d1 d2

theorem r1_GL_cong (l1 l2 T N q d1 d2 x y x' y' : ℤ) (hx : x' ≡ x [ZMOD q]) (hy : y' ≡ y [ZMOD q]) :
    Gnum l1 l2 T N x' y' d1 d2 ≡ Gnum l1 l2 T N x y d1 d2 [ZMOD q] := by
  have hn : normZ T N x' y' ≡ normZ T N x y [ZMOD q] :=
    ((hx.pow 2).add ((hx.mul_left T).mul hy)).add ((hy.pow 2).mul_left N)
  have hB : Bf T N x' y' d1 d2 ≡ Bf T N x y d1 d2 [ZMOD q] :=
    (((hx.mul_left 2).mul_right d1).add
      (((hx.mul_right d2).add (hy.mul_right d1)).mul_left T)).add ((hy.mul_left (2 * N)).mul_right d2)
  exact (hn.mul_left _).sub (((hx.mul_left l1).add (hy.mul_left l2)).mul hB)

theorem r1_GL_hom (l1 l2 T N g d1 d2 x y : ℤ) :
    Gnum l1 l2 T N (g * x) (g * y) d1 d2 = g ^ 2 * Gnum l1 l2 T N x y d1 d2 := by
  simp only [Gnum, Bf, normZ]; ring

/-- (S1) for any quadratic-form numerator `P`, cleared of denominators. -/
theorem r1_quad_shift (T N g q : ℤ) (P : ℤ → ℤ → ℤ)
    (hcong : ∀ x y x' y', x' ≡ x [ZMOD q] → y' ≡ y [ZMOD q] → P x' y' ≡ P x y [ZMOD q])
    (hhom : ∀ x y, P (g * x) (g * y) = g ^ 2 * P x y)
    (x y x' y' : ℤ) (hx : x' ≡ g * x [ZMOD q]) (hy : y' ≡ g * y [ZMOD q]) :
    q ∣ g ^ 2 * P x' y' * normZ T N x y ^ 2 - P x y * normZ T N x' y' ^ 2 := by
  have hn : normZ T N x' y' ≡ normZ T N (g * x) (g * y) [ZMOD q] :=
    ((hx.pow 2).add ((hx.mul_left T).mul hy)).add ((hy.pow 2).mul_left N)
  have hA := hcong _ _ _ _ hx hy
  have h1 : P x y * normZ T N x' y' ^ 2 ≡ P x y * normZ T N (g * x) (g * y) ^ 2 [ZMOD q] :=
    (hn.pow 2).mul_left _
  have h2 : g ^ 2 * P x' y' * normZ T N x y ^ 2 ≡
      g ^ 2 * P (g * x) (g * y) * normZ T N x y ^ 2 [ZMOD q] := (hA.mul_left _).mul_right _
  have e : P x y * normZ T N (g * x) (g * y) ^ 2 =
      g ^ 2 * P (g * x) (g * y) * normZ T N x y ^ 2 := by
    rw [hhom]; simp only [normZ]; ring
  rw [e] at h1
  exact (h1.trans h2.symm).dvd

/-- (V) on any `rho2 g q`-stable subset of the block. -/
theorem r1_set_vanish {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g c : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) (hc : ¬ (p : ℤ) ∣ c) (hgc : g ^ 2 - 1 = c)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ block p k)
    (hmap : ∀ z ∈ S, rho2 g ((p : ℤ) ^ k) z ∈ S) (F : ℤ × ℤ → ℚ)
    (key : ∀ z ∈ S, PI p k ((g : ℚ) ^ 2 * F (rho2 g ((p : ℤ) ^ k) z) - F z)) :
    PI p k (∑ z ∈ S, F z) := by
  have hinj : Set.InjOn (rho2 g ((p : ℤ) ^ k)) S :=
    (r1_rho2_block hp hk hg).2.mono (by intro z hz; exact Finset.mem_coe.mpr (hS (Finset.mem_coe.mp hz)))
  have hs := r1_PI_sum hp S _ key
  rw [sum_sub_distrib, ← mul_sum, r1_sum_perm S _ hmap hinj F] at hs
  apply r1_PI_cancel hp hc
  have hQ : (g : ℚ) ^ 2 - 1 = c := by exact_mod_cast hgc
  rw [← hQ]
  convert hs using 1
  ring

/-- (V) for `Σ_S P(z)/norm(z)²`, `P` a quadratic form, `S` ⊆ block stable under `rho2 2 q`. -/
theorem r1_quad_vanish {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {k : ℕ} (hk : 1 ≤ k) (T N : ℤ)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ block p k)
    (hmap : ∀ z ∈ S, rho2 2 ((p : ℤ) ^ k) z ∈ S) (P : ℤ → ℤ → ℤ)
    (hcong : ∀ x y x' y', x' ≡ x [ZMOD (p : ℤ) ^ k] → y' ≡ y [ZMOD (p : ℤ) ^ k] →
      P x' y' ≡ P x y [ZMOD (p : ℤ) ^ k])
    (hhom : ∀ x y, P (2 * x) (2 * y) = 2 ^ 2 * P x y) :
    PI p k (∑ z ∈ S, (P z.1 z.2 : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2) := by
  have h3z : (3 : ℤ) < (p : ℤ) := by exact_mod_cast h3
  have hg : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  have hc : ¬ (p : ℤ) ∣ 3 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  refine r1_set_vanish hp hk hg hc (by norm_num) S hS hmap
    (fun z => (P z.1 z.2 : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2) ?_
  intro z hz
  have hzb := hS hz
  have hz' := (r1_rho2_block hp hk hg).1 z hzb
  have hn := r1_norm_not_dvd hp hin (r1_mem_block.mp hzb).2
  have hn' := r1_norm_not_dvd hp hin (r1_mem_block.mp hz').2
  obtain ⟨d1, e1⟩ := r1_rho_cong 2 ((p : ℤ) ^ k) z.1
  obtain ⟨d2, e2⟩ := r1_rho_cong 2 ((p : ℤ) ^ k) z.2
  have hx : (rho2 2 ((p : ℤ) ^ k) z).1 ≡ 2 * z.1 [ZMOD (p : ℤ) ^ k] := by
    show rho 2 ((p : ℤ) ^ k) z.1 ≡ 2 * z.1 [ZMOD (p : ℤ) ^ k]
    rw [e1]
    exact Int.modEq_iff_dvd.mpr ⟨-d1, by ring⟩
  have hy : (rho2 2 ((p : ℤ) ^ k) z).2 ≡ 2 * z.2 [ZMOD (p : ℤ) ^ k] := by
    show rho 2 ((p : ℤ) ^ k) z.2 ≡ 2 * z.2 [ZMOD (p : ℤ) ^ k]
    rw [e2]
    exact Int.modEq_iff_dvd.mpr ⟨-d2, by ring⟩
  obtain ⟨cA, hA⟩ := r1_quad_shift T N 2 ((p : ℤ) ^ k) P hcong hhom z.1 z.2 _ _ hx hy
  exact r1_PI_frac hp hn hn' hA

theorem r1_PI_mul_pow {p m : ℕ} {s : ℚ} (h : PI p m s) : PI p (2 * m) ((p : ℚ) ^ m * s) := by
  obtain ⟨a, b, hb, rfl⟩ := h
  exact ⟨a, b, hb, by ring⟩

/-- (S2) rational form. -/
theorem r1_PI_frac2 {p : ℕ} (hp : p.Prime) {m : ℕ} {L L' n n' G c : ℤ} (hn : ¬ (p : ℤ) ∣ n)
    (hn' : ¬ (p : ℤ) ∣ n')
    (h : n * (L' * n + L * n') - (p : ℤ) ^ m * G * n' = ((p : ℤ) ^ m) ^ 2 * c) :
    PI p (2 * m) ((L' : ℚ) / (n' : ℚ) + (L : ℚ) / (n : ℚ) - (p : ℚ) ^ m * ((G : ℚ) / (n : ℚ) ^ 2)) := by
  have hpp := Nat.prime_iff_prime_int.mp hp
  refine ⟨c, n ^ 2 * n',
    fun h => (hpp.dvd_or_dvd h).elim (fun h => hn (hpp.dvd_of_dvd_pow h)) hn', ?_⟩
  have hQ : (n : ℚ) * (L' * n + L * n') - (p : ℚ) ^ m * G * n' = ((p : ℚ) ^ m) ^ 2 * c := by
    exact_mod_cast h
  have h0 := r1_cast_ne_zero hn
  have h0' := r1_cast_ne_zero hn'
  rw [show (p : ℚ) ^ (2 * m) = ((p : ℚ) ^ m) ^ 2 by ring]
  push_cast
  rw [← hQ]
  field_simp

/-- (S2): for `z' = -z + q d`, `L(z')/norm(z') + L(z)/norm(z) ≡ q · Gnum(z,d)/norm(z)² (mod q²)`. -/
theorem r1_inv_shift2 {p : ℕ} (hp : p.Prime) {m : ℕ} (l1 l2 T N x y d1 d2 : ℤ)
    (hn : ¬ (p : ℤ) ∣ normZ T N x y)
    (hn' : ¬ (p : ℤ) ∣ normZ T N (-x + (p : ℤ) ^ m * d1) (-y + (p : ℤ) ^ m * d2)) :
    PI p (2 * m)
      (((l1 * (-x + (p : ℤ) ^ m * d1) + l2 * (-y + (p : ℤ) ^ m * d2) : ℤ) : ℚ) /
          (normZ T N (-x + (p : ℤ) ^ m * d1) (-y + (p : ℤ) ^ m * d2) : ℚ) +
        ((l1 * x + l2 * y : ℤ) : ℚ) / (normZ T N x y : ℚ) -
        (p : ℚ) ^ m * ((Gnum l1 l2 T N x y d1 d2 : ℚ) / (normZ T N x y : ℚ) ^ 2)) := by
  refine r1_PI_frac2 hp hn hn'
    (c := normZ T N x y * (l1 * x + l2 * y) * normZ T N d1 d2 +
      Gnum l1 l2 T N x y d1 d2 * Bf T N x y d1 d2 -
      (p : ℤ) ^ m * Gnum l1 l2 T N x y d1 d2 * normZ T N d1 d2) ?_
  simp only [Gnum, Bf, normZ]
  ring

/-- Core of (H1): `Σ_block L(z)/norm(z) ∈ p^(2k) ℤ_(p)` for every integer linear form `L`. -/
theorem r1_H1_gen (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (k : ℕ) (hk : 1 ≤ k) (l1 l2 : ℤ) :
    PI p (2 * k) (∑ z ∈ block p k, ((l1 * z.1 + l2 * z.2 : ℤ) : ℚ) / (normZ T N z.1 z.2 : ℚ)) := by
  have hpp := Nat.prime_iff_prime_int.mp hp
  have h3z : (3 : ℤ) < (p : ℤ) := by exact_mod_cast h3
  have hneg : ¬ (p : ℤ) ∣ (-1) := by
    intro h
    exact hpp.not_dvd_one ((dvd_neg).mp h)
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  have hg2 : ¬ (p : ℤ) ∣ (2 : ℤ) := h2
  -- the three first-order sums vanish mod p^k
  have hA : PI p k (∑ z ∈ block p k,
      (Gnum l1 l2 T N z.1 z.2 1 1 : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2) :=
    r1_quad_vanish hp h3 hk T N hin (block p k) (Finset.Subset.refl _)
      (r1_rho2_block hp hk hg2).1 (fun x y => Gnum l1 l2 T N x y 1 1)
      (fun x y x' y' hx hy => r1_GL_cong l1 l2 T N _ 1 1 x y x' y' hx hy)
      (fun x y => r1_GL_hom l1 l2 T N 2 1 1 x y)
  have hB : PI p k (∑ z ∈ block p k, if z.1 = (p : ℤ) ^ k then
      (Gnum l1 l2 T N z.1 z.2 1 0 : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2 else 0) := by
    rw [← sum_filter]
    exact r1_quad_vanish hp h3 hk T N hin (rowS p k) (filter_subset _ _)
      (r1_rho2_row hp hk hg2).1 (fun x y => Gnum l1 l2 T N x y 1 0)
      (fun x y x' y' hx hy => r1_GL_cong l1 l2 T N _ 1 0 x y x' y' hx hy)
      (fun x y => r1_GL_hom l1 l2 T N 2 1 0 x y)
  have hC : PI p k (∑ z ∈ block p k, if z.2 = (p : ℤ) ^ k then
      (Gnum l1 l2 T N z.1 z.2 0 1 : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2 else 0) := by
    rw [← sum_filter]
    exact r1_quad_vanish hp h3 hk T N hin (colS p k) (filter_subset _ _)
      (r1_rho2_col hp hk hg2).1 (fun x y => Gnum l1 l2 T N x y 0 1)
      (fun x y x' y' hx hy => r1_GL_cong l1 l2 T N _ 0 1 x y x' y' hx hy)
      (fun x y => r1_GL_hom l1 l2 T N 2 0 1 x y)
  -- notation
  let F : ℤ × ℤ → ℚ := fun z => ((l1 * z.1 + l2 * z.2 : ℤ) : ℚ) / (normZ T N z.1 z.2 : ℚ)
  let Gt : ℤ × ℤ → ℚ := fun z =>
    (Gnum l1 l2 T N z.1 z.2 (if z.1 = (p : ℤ) ^ k then 2 else 1)
      (if z.2 = (p : ℤ) ^ k then 2 else 1) : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2
  -- pointwise second-order shift
  have key : ∀ z ∈ block p k,
      PI p (2 * k) (F (rho2 (-1) ((p : ℤ) ^ k) z) + F z - (p : ℚ) ^ k * Gt z) := by
    intro z hz
    have hz' := (r1_rho2_block hp hk hneg).1 z hz
    have e := r1_rho2_neg z hz
    rw [e] at hz' ⊢
    have hn := r1_norm_not_dvd hp hin (r1_mem_block.mp hz).2
    have hn' : ¬ (p : ℤ) ∣ normZ T N (-z.1 + (p : ℤ) ^ k * (if z.1 = (p : ℤ) ^ k then 2 else 1))
        (-z.2 + (p : ℤ) ^ k * (if z.2 = (p : ℤ) ^ k then 2 else 1)) :=
      r1_norm_not_dvd hp hin (r1_mem_block.mp hz').2
    exact r1_inv_shift2 hp l1 l2 T N z.1 z.2 _ _ hn hn'
  have hE := r1_PI_sum hp (block p k) _ key
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, r1_block_sum_perm hp hk hneg F] at hE
  -- the first-order sum splits into block + row + column parts
  have hGt : ∑ z ∈ block p k, Gt z =
      (∑ z ∈ block p k, (Gnum l1 l2 T N z.1 z.2 1 1 : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2) +
      (∑ z ∈ block p k, if z.1 = (p : ℤ) ^ k then
        (Gnum l1 l2 T N z.1 z.2 1 0 : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2 else 0) +
      (∑ z ∈ block p k, if z.2 = (p : ℤ) ^ k then
        (Gnum l1 l2 T N z.1 z.2 0 1 : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2 else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    show (Gnum l1 l2 T N z.1 z.2 (if z.1 = (p : ℤ) ^ k then 2 else 1)
      (if z.2 = (p : ℤ) ^ k then 2 else 1) : ℚ) / (normZ T N z.1 z.2 : ℚ) ^ 2 = _
    split_ifs <;> simp only [Gnum, Bf] <;> push_cast <;> ring
  have hG : PI p k (∑ z ∈ block p k, Gt z) := by
    rw [hGt]
    exact r1_PI_add hp (r1_PI_add hp hA hB) hC
  have hfin := r1_PI_add hp hE (r1_PI_mul_pow hG)
  apply r1_PI_cancel hp h2
  convert hfin using 1
  show ((2 : ℤ) : ℚ) * ∑ z ∈ block p k, F z = _
  rw [Int.cast_ofNat]
  ring

theorem r1_powQ_one (T N : ℤ) (u : ℚ × ℚ) : powQ T N u 1 = u := by
  refine Prod.ext ?_ ?_ <;> simp [powQ, mul]

/-- The r = 1 half of Calderón's Conjecture 6.3 (valid already for p > 3; Δ < 0 is not needed). -/
theorem r1_H1 (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (k : ℕ) (hk : 1 ≤ k) :
    PI p (2 * k) (H T N p k 1).1 ∧ PI p (2 * k) (H T N p k 1).2 := by
  constructor
  · have h := r1_H1_gen T N p hp h3 hin k hk 1 T
    have e : (H T N p k 1).1 =
        ∑ z ∈ block p k, ((1 * z.1 + T * z.2 : ℤ) : ℚ) / (normZ T N z.1 z.2 : ℚ) := by
      rw [H, Prod.fst_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [r1_powQ_one]
      simp [invZ]
    rw [e]
    exact h
  · have h := r1_H1_gen T N p hp h3 hin k hk 0 (-1)
    have e : (H T N p k 1).2 =
        ∑ z ∈ block p k, ((0 * z.1 + (-1) * z.2 : ℤ) : ℚ) / (normZ T N z.1 z.2 : ℚ) := by
      rw [H, Prod.snd_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [r1_powQ_one]
      simp [invZ]
    rw [e]
    exact h

end CalderonQuad64.C63

namespace CalderonQuad64
section
variable {T N : ℤ} {p m n : ℕ} {x y : K T N}

/- Arithmetic of the local ring in coordinates. -/
theorem r1b_PI_int (hp : p.Prime) (a : ℤ) : PI p 0 (a : ℚ) :=
  ⟨a, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp⟩

theorem r1b_PI_mul (hp : p.Prime) {a b : ℚ} (ha : PI p m a) (hb : PI p n b) :
    PI p (m + n) (a * b) := by
  obtain ⟨u,v,hv,rfl⟩ := ha
  obtain ⟨r,s,hs,rfl⟩ := hb
  refine ⟨u*r,v*s,fun h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim hv hs,?_⟩
  push_cast
  rw [div_mul_div_comm, pow_add]
  ring

theorem r1b_PI_neg {a : ℚ} (ha : PI p m a) : PI p m (-a) := by
  obtain ⟨u,v,hv,rfl⟩ := ha
  exact ⟨-u,v,hv,by simp [neg_div]⟩

theorem r1b_PIK_add (hp : p.Prime) (hx : PIK p m x) (hy : PIK p m y) :
    PIK p m (x+y) :=
  ⟨C63.r1_PI_add hp hx.1 hy.1, C63.r1_PI_add hp hx.2 hy.2⟩

theorem r1b_PIK_neg (hx : PIK p m x) : PIK p m (-x) :=
  ⟨r1b_PI_neg hx.1, r1b_PI_neg hx.2⟩

theorem r1b_PIK_sub (hp : p.Prime) (hx : PIK p m x) (hy : PIK p m y) :
    PIK p m (x-y) := by
  rw [sub_eq_add_neg]
  exact r1b_PIK_add hp hx (r1b_PIK_neg hy)

theorem r1b_PIK_mul (hp : p.Prime) (hx : PIK p m x) (hy : PIK p n y) :
    PIK p (m+n) (x*y) := by
  have H (a : ℚ) (ha : PI p 0 a) : PI p m (a * x.im) := by
    simpa only [zero_add] using r1b_PI_mul hp ha hx.2
  exact ⟨C63.r1_PI_add hp (r1b_PI_mul hp hx.1 hy.1)
    (r1b_PI_mul hp (H _ (r1b_PI_neg (r1b_PI_int hp N))) hy.2),
    C63.r1_PI_add hp (C63.r1_PI_add hp (r1b_PI_mul hp hx.1 hy.2)
      (r1b_PI_mul hp hx.2 hy.1)) (r1b_PI_mul hp (H _ (r1b_PI_int hp T)) hy.2)⟩

theorem r1b_zK_mem (hp : p.Prime) (z : ℤ × ℤ) : PIK p 0 (zK T N z) :=
  ⟨r1b_PI_int hp _,r1b_PI_int hp _⟩

/-- Z_(p)[w] as a subring of K. -/
def ZpK (T N : ℤ) (p : ℕ) (hp : p.Prime) : Subring (K T N) where
  carrier := {x | PIK p 0 x}
  add_mem' := fun hx hy => r1b_PIK_add hp hx hy
  mul_mem' := fun hx hy => r1b_PIK_mul hp hx hy
  neg_mem' := fun hx => r1b_PIK_neg hx
  zero_mem' := ⟨C63.r1_PI_zero hp 0, C63.r1_PI_zero hp 0⟩
  one_mem' := ⟨show PI p 0 1 from by simpa using r1b_PI_int hp 1, C63.r1_PI_zero hp 0⟩

end

/- The first two Newton coefficients and an integral cubic remainder. -/
theorem r1b_prod_one_add {R ι : Type*} [CommRing R] [DecidableEq ι] (S : Subring R) (s : Finset ι)
    (a : ι → R) (c : R) (ha : ∀ i ∈ s, a i ∈ S) (hc : c ∈ S) :
    ∃ E W : R, E ∈ S ∧ W ∈ S ∧ 2 * E = (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2 ∧
      ∏ i ∈ s, (1 + c * a i) = 1 + c * ∑ i ∈ s, a i + c ^ 2 * E + c ^ 3 * W := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,S.zero_mem,S.zero_mem,by simp,by simp⟩
  | @insert i s hi ih =>
    have hai := ha i (mem_insert_self i s)
    have hs : ∀ j ∈ s, a j ∈ S := fun j hj => ha j (mem_insert_of_mem hj)
    obtain ⟨E,W,hE,hW,e,f⟩ := ih hs
    refine ⟨E + (∑ j ∈ s, a j) * a i, W + E * a i + c * W * a i,
      S.add_mem hE (S.mul_mem (S.sum_mem hs) hai),
      S.add_mem (S.add_mem hW (S.mul_mem hE hai)) (S.mul_mem (S.mul_mem hc hW) hai),?_,?_⟩
    · rw [sum_insert hi, sum_insert hi]
      linear_combination e
    · rw [prod_insert hi, sum_insert hi, f]
      ring

/-- 1/z for a lattice point, as an explicit element. -/
def invK (T N : ℤ) (z : ℤ × ℤ) : K T N :=
  ⟨((z.1 + T * z.2 : ℤ) : ℚ) / (nrm T N z : ℚ), ((-z.2 : ℤ) : ℚ) / (nrm T N z : ℚ)⟩

theorem r1b_invK_mul (T N : ℤ) (z : ℤ × ℤ) (h : nrm T N z ≠ 0) :
    zK T N z * invK T N z = 1 := by
  have hn : (nrm T N z : ℚ) ≠ 0 := by exact_mod_cast h
  apply QuadraticAlgebra.ext <;>
    simp only [zK,invK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;>
    field_simp <;> simp only [nrm] <;> push_cast <;> ring

theorem r1b_invK_mem (T N : ℤ) (p : ℕ) (hp : p.Prime) (z : ℤ × ℤ)
    (h : ¬ (p : ℤ) ∣ nrm T N z) : PIK p 0 (invK T N z) :=
  ⟨⟨z.1 + T * z.2,_,h,by simp [invK]⟩,⟨-z.2,_,h,by simp [invK]⟩⟩

/- Transport the reciprocal sums from pairs to the quadratic algebra. -/
theorem r1b_ofK_sum {T N : ℤ} {ι : Type*} (s : Finset ι) (a : ι → K T N) :
    ofK (∑ i ∈ s, a i) = ∑ i ∈ s, ofK (a i) :=
  map_sum (show K T N →+ ℚ × ℚ from { toFun := ofK, map_zero' := rfl, map_add' := fun _ _ => rfl }) a s

theorem r1b_ofK_mul {T N : ℤ} (x y : K T N) :
    ofK (x * y) = C63.mul T N (ofK x) (ofK y) := by
  apply Prod.ext <;> simp [ofK,C63.mul] <;> ring

theorem r1b_H1 (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (k : ℕ) (hk : 1 ≤ k) :
    PIK p (2 * k) (∑ z ∈ block p k, invK T N z) := by
  change C63.PI2 p (2*k) (ofK (∑ z ∈ block p k, invK T N z))
  rw [r1b_ofK_sum]
  have h : C63.PI2 p (2*k) (C63.H T N p k 1) := C63.r1_H1 T N p hp h3 hin k hk
  simp only [C63.H, C63.r1_powQ_one] at h
  exact h

theorem r1b_H2 (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (k : ℕ) (hk : 1 ≤ k) :
    PIK p k (∑ z ∈ block p k, (invK T N z) ^ 2) := by
  change C63.PI2 p k (ofK (∑ z ∈ block p k, (invK T N z)^2))
  rw [r1b_ofK_sum]
  have e (u : ℚ × ℚ) : C63.powQ T N u 2 = C63.mul T N u u := by
    rw [C63.powQ, C63.r1_powQ_one]
  have h : C63.PI2 p k (C63.H T N p k 2) := C63.r1_H2 T N p hp h3 hin k hk
  simp only [C63.H,e] at h
  simp only [sq,r1b_ofK_mul]
  exact h

section
variable {T N : ℤ} {p m n : ℕ} {x y : K T N}

theorem r1b_PI_weaken (hm : n ≤ m) {a : ℚ} (ha : PI p m a) : PI p n a := by
  obtain ⟨u,v,hv,rfl⟩ := ha
  refine ⟨(p:ℤ)^(m-n)*u,v,hv,?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]

theorem r1b_PIK_weaken (hm : n ≤ m) (hx : PIK p m x) : PIK p n x :=
  ⟨r1b_PI_weaken hm hx.1, r1b_PI_weaken hm hx.2⟩

theorem r1b_PIK_half (hp : p.Prime) (h3 : 3 < p) (hx : PIK p m (2*x)) : PIK p m x := by
  have hc : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  rw [two_mul] at hx
  constructor
  · apply C63.r1_PI_cancel hp hc
    rw [Int.cast_ofNat,two_mul]; exact hx.1
  · apply C63.r1_PI_cancel hp hc
    rw [Int.cast_ofNat,two_mul]; exact hx.2

theorem r1b_PIK_prod (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → K T N)
    (hf : ∀ i ∈ s, PIK p 0 (f i)) : PIK p 0 (∏ i ∈ s, f i) :=
  (ZpK T N p hp).prod_mem hf

theorem r1b_block_mem (hp : p.Prime) (k : ℕ) (t : ℤ × ℤ) :
    PIK p 0 (blockProd T N p k t) :=
  r1b_PIK_prod hp _ _ (fun _ _ => r1b_zK_mem hp _)

theorem r1b_shift_mem (hp : p.Prime) (k : ℕ) (t : ℤ × ℤ) :
    PIK p k (zK T N ((p : ℤ)^k*t.1,(p : ℤ)^k*t.2)) := by
  have h (a : ℤ) : PI p k (((p : ℤ)^k*a : ℤ) : ℚ) :=
    ⟨a,1,(Nat.prime_iff_prime_int.mp hp).not_dvd_one,by simp⟩
  exact ⟨h _,h _⟩

/- Apply the expansion at a shift divisible by p^k. -/
theorem r1b_newton (hp : p.Prime) (h3 : 3 < p) (k : ℕ) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → K T N) (c : K T N)
    (ha : ∀ i ∈ s, PIK p 0 (a i)) (hc : PIK p k c)
    (h1 : PIK p (2*k) (∑ i ∈ s, a i)) (h2 : PIK p k (∑ i ∈ s, (a i)^2)) :
    PIK p (3*k) ((∏ i ∈ s, (1 + c * a i)) - 1) := by
  obtain ⟨E,W,_,hW,e,f⟩ := r1b_prod_one_add (ZpK T N p hp) s a c ha
    (r1b_PIK_weaken (Nat.zero_le k) hc)
  have hE : PIK p k E := by
    apply r1b_PIK_half hp h3
    rw [e,sq]
    exact r1b_PIK_sub hp (r1b_PIK_weaken (by omega) (r1b_PIK_mul hp h1 h1)) h2
  rw [f,show ∀ u v w : K T N, 1 + u + v + w - 1 = u + v + w by intros; ring]
  have hh := r1b_PIK_mul hp hc hc
  apply r1b_PIK_add hp
  · apply r1b_PIK_add hp
    · exact r1b_PIK_weaken (by omega) (r1b_PIK_mul hp hc h1)
    · rw [sq]
      exact r1b_PIK_weaken (by omega) (r1b_PIK_mul hp hh hE)
  · rw [pow_succ, sq]
    exact r1b_PIK_weaken (by omega) (r1b_PIK_mul hp (r1b_PIK_mul hp hh hc)
      (show PIK p 0 W from hW))

end

theorem r1b_block_cong (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (k : ℕ) (hk : 1 ≤ k) (t : ℤ × ℤ) :
    PIK p (3 * k) (blockProd T N p k t - blockProd T N p k (0, 0)) := by
  let c := zK T N ((p : ℤ)^k*t.1,(p : ℤ)^k*t.2)
  have hn (z) (hz : z ∈ block p k) : ¬ (p : ℤ) ∣ nrm T N z :=
    C63.r1_norm_not_dvd hp hin (mem_filter.mp hz).2
  have h := r1b_newton hp h3 k (block p k) (invK T N) c
    (fun z hz => r1b_invK_mem T N p hp z (hn z hz)) (r1b_shift_mem hp k t)
    (r1b_H1 T N p hp h3 hin k hk) (r1b_H2 T N p hp h3 hin k hk)
  have e : blockProd T N p k t =
      blockProd T N p k (0,0) * ∏ z ∈ block p k, (1 + c * invK T N z) := by
    simp only [blockProd,mul_zero,add_zero,← prod_mul_distrib]
    refine prod_congr rfl fun z hz => ?_
    have hz0 : nrm T N z ≠ 0 := fun h0 => hn z hz (by rw [h0]; exact dvd_zero _)
    rw [mul_add, mul_one, mul_left_comm (zK T N z), r1b_invK_mul T N z hz0, mul_one]
    apply QuadraticAlgebra.ext <;> simp [zK,c]
  rw [e, ← mul_sub_one]
  simpa only [zero_add] using r1b_PIK_mul hp (r1b_block_mem (T:=T) (N:=N) hp k (0,0)) h

/- Equal numbers of blocks give congruent products. Inverses come from the individual lattice points. -/
theorem r1b_prod_cong {T N : ℤ} {p m : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (f : ι → K T N) (g : K T N) (hf : ∀ i, PIK p 0 (f i))
    (hg : PIK p 0 g) (h : ∀ i, PIK p m (f i - g)) :
    PIK p m ((∏ i ∈ s, f i) - g^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show PIK p m (0 : K T N) from
      ⟨C63.r1_PI_zero hp m, C63.r1_PI_zero hp m⟩)
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ]
    have h1 := r1b_PIK_mul hp (h i) (r1b_PIK_prod hp s f (fun j _ => hf j))
    have h2 := r1b_PIK_mul hp ih hg
    convert r1b_PIK_add hp h1 h2 using 1
    ring

theorem r1b_blocks_cong (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (k : ℕ) (hk : 1 ≤ k)
    (s1 s2 : Finset (ℤ × ℤ)) (h : s1.card = s2.card) :
    PIK p (3 * k) ((∏ t ∈ s1, blockProd T N p k t) - ∏ t ∈ s2, blockProd T N p k t) := by
  have hs (s : Finset (ℤ × ℤ)) := r1b_prod_cong hp s (blockProd T N p k)
    (blockProd T N p k (0,0)) (r1b_block_mem hp k) (r1b_block_mem hp k _)
    (r1b_block_cong T N p hp h3 hin k hk)
  have h1 := hs s1
  rw [h] at h1
  simpa only [sub_sub_sub_cancel_right] using r1b_PIK_sub hp h1 (hs s2)

theorem r1b_lattice_unit (T N : ℤ) (p : ℕ) (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ × ℤ) (hf : ∀ i ∈ s, ¬ ((p:ℤ) ∣ (f i).1 ∧ (p:ℤ) ∣ (f i).2)) :
    ∃ w : K T N, PIK p 0 w ∧ (∏ i ∈ s, zK T N (f i)) * w = 1 := by
  have hn (i) (hi : i ∈ s) : ¬ (p : ℤ) ∣ nrm T N (f i) :=
    C63.r1_norm_not_dvd hp hin (hf i hi)
  refine ⟨∏ i ∈ s, invK T N (f i),r1b_PIK_prod hp _ _
    (fun i hi => r1b_invK_mem T N p hp _ (hn i hi)),?_⟩
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i hi => r1b_invK_mul T N _ (fun h => hn i hi (by rw [h]; exact dvd_zero _))

theorem r1b_translate_iff {p k : ℕ} (hk : 1 ≤ k) (x t : ℤ) :
    (p : ℤ) ∣ x + (p : ℤ)^k * t ↔ (p : ℤ) ∣ x :=
  dvd_add_left (dvd_mul_of_dvd_left (C63.r1_dvd_pow hk) t)

theorem r1b_blocks_unit (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (k : ℕ) (hk : 1 ≤ k)
    (s : Finset (ℤ × ℤ)) :
    ∃ w : K T N, PIK p 0 w ∧ (∏ t ∈ s, blockProd T N p k t) * w = 1 := by
  unfold blockProd
  rw [← Finset.prod_product']
  apply r1b_lattice_unit T N p hp hin
  rintro ⟨t,z⟩ hz
  simp only [r1b_translate_iff hk]
  exact (mem_filter.mp (mem_product.mp hz).2).2

/- From the statement’s list products to half-open integer boxes. -/
theorem r1b_toK_mul (T N : ℤ) (u v : ℚ × ℚ) :
    toK T N (mul T N u v) = toK T N u * toK T N v := by
  apply QuadraticAlgebra.ext <;> simp [mul,toK] <;> ring

theorem r1b_fold (T N : ℤ) (l : List (ℚ × ℚ)) (x : ℚ × ℚ) :
    toK T N (l.foldl (mul T N) x) = toK T N x * (l.map (toK T N)).prod := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,ih,r1b_toK_mul,List.map_cons,List.prod_cons,mul_assoc]

theorem r1b_list_range (T N : ℤ) (D : ℕ) (g : ℕ → ℚ × ℚ) :
    (((List.range D).map g).map (toK T N)).prod =
      ∏ j ∈ range D, toK T N (g j) := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.prod_append,ih,prod_range_succ]
    simp

theorem r1b_prodList (T N : ℤ) (C D : ℕ) (g : ℕ → ℕ → ℚ × ℚ) :
    toK T N (prodList T N ((List.range C).flatMap fun i => (List.range D).map (g i))) =
      ∏ z ∈ range C ×ˢ range D, toK T N (g z.1 z.2) := by
  rw [prodList,r1b_fold,show toK T N (1,0) = 1 from rfl,one_mul,prod_product]
  induction C with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.prod_append,ih,prod_range_succ]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,r1b_list_range]

theorem r1b_num (T N : ℤ) (A B C D : ℕ) :
    toK T N (numR T N A B C D) = Pbox T N (box (A-C) A (B-D) B) := by
  unfold numR Pbox
  have e (l : List ℕ) : (l.flatMap fun (n : ℕ) => [(n:ℤ)]) = l.map (fun (n : ℕ) => (n:ℤ)) := by
    induction l <;> simp_all
  simp only [List.bind_eq_flatMap, List.pure_def,e, List.flatMap_map, List.map_map, Function.comp_def]
  rw [r1b_prodList]
  refine prod_bij' (fun z _ => ((A:ℤ)-z.1,(B:ℤ)-z.2))
    (fun z _ => ((A-z.1).toNat,(B-z.2).toNat)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    rintro ⟨x,y⟩ h
    simp [box,Prod.ext_iff] at h ⊢
    <;> omega

theorem r1b_den (T N : ℤ) (C D : ℕ) :
    toK T N (denR T N C D) = Pbox T N (box 0 C 0 D) := by
  unfold denR Pbox
  rw [r1b_prodList]
  refine prod_bij' (fun z _ => ((z.1:ℤ)+1,(z.2:ℤ)+1))
    (fun z _ => ((z.1-1).toNat,(z.2-1).toNat)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h; simp [box] at h ⊢; omega
  · rintro ⟨x,y⟩ h; simp [box] at h ⊢; omega
  · rintro ⟨x,y⟩ h; simp
  · rintro ⟨x,y⟩ h; simp [box] at h ⊢; omega
  · intro z _
    simp [toK,zK]

theorem r1q_norm_mul (T N : ℤ) (x y : K T N) :
    (x * y).re ^ 2 + T * (x * y).re * (x * y).im + N * (x * y).im ^ 2 =
      (x.re ^ 2 + T * x.re * x.im + N * x.im ^ 2) * (y.re ^ 2 + T * y.re * y.im + N * y.im ^ 2) := by
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

theorem r1q_norm_ne_zero_of_unit (T N : ℤ) (x : K T N) (hx : IsUnit x) :
    x.re ^ 2 + T * x.re * x.im + N * x.im ^ 2 ≠ 0 := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have h := r1q_norm_mul T N x y
  rw [hy] at h
  simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at h
  intro h0
  rw [h0] at h
  norm_num at h

theorem r1q_inv (T N : ℤ) (u : ℚ × ℚ)
    (hu : IsUnit (toK T N u)) : toK T N u * toK T N (inv T N u) = 1 := by
  have hn : u.1^2 + T*u.1*u.2 + N*u.2^2 ≠ 0 := r1q_norm_ne_zero_of_unit T N (toK T N u) hu
  apply QuadraticAlgebra.ext <;>
    simp only [toK,inv,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;>
    generalize hdv : (u.1^2 + T*u.1*u.2 + N*u.2^2) = v at hn ⊢ <;>
    field_simp <;> rw [← hdv] <;> ring

theorem r1q_nrm_ne_zero (T N : ℤ) (hd : ¬ IsSquare (T ^ 2 - 4 * N)) (z : ℤ × ℤ)
    (hz : z ≠ (0, 0)) : nrm T N z ≠ 0 := by
  obtain ⟨x, y⟩ := z
  unfold nrm
  intro h0
  simp only at h0
  have hsq : (2 * x + T * y) ^ 2 = (T ^ 2 - 4 * N) * y ^ 2 := by linear_combination 4 * h0
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by simpa using h0
    exact hz (by rw [hx])
  · have hdvd : y ^ 2 ∣ (2 * x + T * y) ^ 2 := ⟨T ^ 2 - 4 * N, by rw [hsq]; ring⟩
    obtain ⟨t, ht⟩ := (Int.pow_dvd_pow_iff (two_ne_zero)).mp hdvd
    apply hd
    refine ⟨t, ?_⟩
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    apply mul_right_cancel₀ hy2
    rw [← hsq, ht]; ring

theorem r1q_den_unit (T N : ℤ) (hd : ¬ IsSquare (T ^ 2 - 4 * N)) (C D : ℕ) :
    IsUnit (toK T N (denR T N C D)) := by
  rw [r1b_den,isUnit_iff_exists_inv]
  refine ⟨∏ z ∈ box 0 C 0 D, invK T N z,?_⟩
  unfold Pbox
  rw [← prod_mul_distrib]
  refine prod_eq_one fun z hz => r1b_invK_mul T N z ?_
  have hy := (mem_Ioc.mp (mem_product.mp hz).2).1
  refine r1q_nrm_ne_zero T N hd z ?_
  intro h
  rw [h] at hy
  exact lt_irrefl _ hy

theorem r1q_ratio (T N : ℤ) (hd : ¬ IsSquare (T ^ 2 - 4 * N)) (A B C D : ℕ)
    (x : K T N) (h : Pbox T N (box (A-C) A (B-D) B) = Pbox T N (box 0 C 0 D) * x) :
    toK T N (R T N A B C D) = x := by
  rw [← r1b_num, ← r1b_den] at h
  rw [R,r1b_toK_mul,h,mul_right_comm,r1q_inv T N _ (r1q_den_unit T N hd C D),one_mul]

/- Separate the lattice points divisible by p in both coordinates. -/
def ubox (p : ℕ) (s : Finset (ℤ × ℤ)) :=
  s.filter fun z => ¬ ((p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2)

theorem r1b_scale_mem {a b r x : ℤ} (hr : 0 < r) :
    x ∈ Ioc (a/r) (b/r) ↔ r*x ∈ Ioc a b := by
  rw [mem_Ioc,mem_Ioc,Int.ediv_lt_iff_lt_mul hr, Int.le_ediv_iff_mul_le hr,mul_comm x]

theorem r1b_split (T N : ℤ) (p : ℕ) (hp : p.Prime) (a b c d : ℤ) :
    Pbox T N (box a b c d) =
      (p : K T N) ^ (box (a/p) (b/p) (c/p) (d/p)).card *
        Pbox T N (box (a/p) (b/p) (c/p) (d/p)) * Pbox T N (ubox p (box a b c d)) := by
  have h : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  unfold Pbox ubox
  rw [← prod_filter_mul_prod_filter_not (box a b c d)
    (fun z => (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2)]
  congr 1
  symm
  rw [← prod_const,← prod_mul_distrib]
  refine prod_nbij' (fun z => ((p:ℤ)*z.1,(p:ℤ)*z.2)) (fun z => (z.1/p,z.2/p))
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [box,mem_product,r1b_scale_mem h] at hz
    exact mem_filter.mpr ⟨mem_product.mpr hz,dvd_mul_right _ _,dvd_mul_right _ _⟩
  · intro z hz
    obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
    simp only [box,mem_product,r1b_scale_mem h,Int.mul_ediv_cancel_of_dvd hx,
      Int.mul_ediv_cancel_of_dvd hy]
    exact mem_product.mp hz
  · intro z _
    simp only [Int.mul_ediv_cancel_left _ h.ne', Prod.mk.eta]
  · intro z hz
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hz
    rw [Int.mul_ediv_cancel_of_dvd hx,Int.mul_ediv_cancel_of_dvd hy]
  · intro z _
    apply QuadraticAlgebra.ext <;>
      simp [zK]

theorem r1b_ubox_unit (T N : ℤ) (p : ℕ) (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (s : Finset (ℤ × ℤ)) :
    ∃ w : K T N, PIK p 0 w ∧ Pbox T N (ubox p s) * w = 1 :=
  r1b_lattice_unit T N p hp hin (ubox p s) id (fun _ hz => (mem_filter.mp hz).2)

theorem r1b_Pbox_mem {T N : ℤ} {p : ℕ} (hp : p.Prime) (s : Finset (ℤ × ℤ)) :
    PIK p 0 (Pbox T N s) := r1b_PIK_prod hp s _ (fun z _ => r1b_zK_mem hp z)

/- For local integrality the divided numerator contains the smaller numerator rectangle. -/
theorem r1b_floor_subset {p : ℤ} (hp : 0 < p) (a c : ℤ) :
    Ioc (a/p-c/p) (a/p) ⊆ Ioc ((a-c)/p) (a/p) := by
  have h : (a-c)/p ≤ a/p-c/p := by
    rw [le_sub_iff_add_le,Int.le_ediv_iff_mul_le hp,add_mul]
    linarith [Int.ediv_mul_le (a-c) hp.ne',Int.ediv_mul_le c hp.ne']
  intro i hi
  exact mem_Ioc.mpr ⟨lt_of_le_of_lt h (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩

theorem r1b_card (a b c d : ℤ) :
    (box (a-c) a (b-d) b).card = (box 0 c 0 d).card := by
  simp [box,card_product,Int.card_Ioc]

theorem r1b_integral_step {T N : ℤ} {p : ℕ} (hp : p.Prime)
    (u v s t : Finset (ℤ × ℤ)) (h : s ⊆ u) (he : s.card = t.card)
    (x y w : K T N) (hx : PIK p 0 x) (hw : PIK p 0 w)
    (hs : Pbox T N s = Pbox T N t * x) (hy : y * w = 1) :
    ∃ z : K T N, PIK p 0 z ∧
      (p:K T N)^u.card * Pbox T N u * Pbox T N v =
      (p:K T N)^t.card * Pbox T N t * y * z := by
  have hle : t.card ≤ u.card := he ▸ card_le_card h
  have hu : Pbox T N u = Pbox T N (u \ s) * Pbox T N s := (prod_sdiff h).symm
  let S := ZpK T N p hp
  refine ⟨(p:K T N)^(u.card-t.card) * Pbox T N (u \ s) * x * Pbox T N v * w,
    S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.pow_mem (show (p:K T N) ∈ S from (p:S).property) _)
      (r1b_Pbox_mem hp _)) hx) (r1b_Pbox_mem hp _)) hw,?_⟩
  have hpow : (p:K T N)^u.card = (p:K T N)^t.card * (p:K T N)^(u.card-t.card) := by
    rw [← pow_add,Nat.add_sub_of_le hle]
  rw [hu,hs,hpow]
  conv_lhs => rw [← mul_one (_ * Pbox T N v), ← hy]
  ac_rfl

/- Recurse on the width. The excess lattice points and excess powers of p stay integral. -/
theorem r1b_integral (T N : ℤ) (p : ℕ) (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (a b c d : ℤ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ x : K T N, PIK p 0 x ∧ Pbox T N (box (a-c) a (b-d) b) =
      Pbox T N (box 0 c 0 d) * x := by
  by_cases hc0 : c = 0
  · refine ⟨1,(ZpK T N p hp).one_mem,?_⟩
    simp [hc0,Pbox,box]
  have h : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨x,hx,hs⟩ := r1b_integral T N p hp hin (a/p) (b/p) (c/p) (d/p)
    (Int.ediv_nonneg hc h.le) (Int.ediv_nonneg hd h.le)
  obtain ⟨w,hw,hy⟩ := r1b_ubox_unit T N p hp hin (box 0 c 0 d)
  rw [r1b_split T N p hp (a-c),r1b_split T N p hp 0,Int.zero_ediv]
  exact r1b_integral_step hp _ _ _ _
    (product_subset_product (r1b_floor_subset h a c) (r1b_floor_subset h b d))
    (r1b_card _ _ _ _) x _ w hx hw hs hy
termination_by c.toNat
decreasing_by
  have hp' : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
  have hlt : c / (p:ℤ) < c := by
    rw [Int.ediv_lt_iff_lt_mul (by omega)]
    exact lt_mul_of_one_lt_right (by omega) hp'
  omega

/- Partition the unit part by quotient and remainder, using digits from 1 to p^k. -/
def tiles (a b c d : ℤ) : Finset (ℤ × ℤ) := Ico a b ×ˢ Ico c d

theorem r1b_digit {q : ℤ} (hq : 0 < q) (a b x : ℤ) :
    x ∈ Ioc (q*a) (q*b) ↔ (x-1)/q ∈ Ico a b := by
  rw [mem_Ioc, mem_Ico, Int.le_ediv_iff_mul_le hq, Int.ediv_lt_iff_lt_mul hq,
    mul_comm a,mul_comm b]
  omega

theorem r1b_high {q : ℤ} (hq : 0 < q) {z : ℤ} (hz : z ∈ Icc 1 q) (t : ℤ) :
    (z+q*t-1)/q = t := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hz
  rw [show z+q*t-1 = (z-1)+q*t by ring,Int.add_mul_ediv_left _ _ hq.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

theorem r1b_low {q : ℤ} (hq : 0 < q) (x : ℤ) :
    x - q*((x-1)/q) ∈ Icc 1 q := by
  have h1 := Int.ediv_mul_le (x-1) hq.ne'
  have h2 := (Int.ediv_lt_iff_lt_mul hq).mp (show (x-1)/q < (x-1)/q+1 by omega)
  rw [add_mul,one_mul] at h2
  rw [mem_Icc,mul_comm q]
  omega

theorem r1b_tile (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (T N a b c d : ℤ) :
    Pbox T N (ubox p (box ((p:ℤ)^k*a) ((p:ℤ)^k*b) ((p:ℤ)^k*c) ((p:ℤ)^k*d))) =
      ∏ t ∈ tiles a b c d, blockProd T N p k t := by
  let q := (p:ℤ)^k
  have hq : 0 < q := C63.r1_pow_pos hp k
  let high (x : ℤ) := (x-1)/q
  let low (x : ℤ) := x-q*high x
  have hd (x : ℤ) : (p:ℤ) ∣ low x ↔ (p:ℤ) ∣ x := by
    have h := r1b_translate_iff (p:=p) hk (low x) (high x)
    rw [show low x + (p:ℤ)^k * high x = x from sub_add_cancel _ _] at h
    exact h.symm
  have hl (x : ℤ) (hx : x ∈ Icc 1 q) (t : ℤ) : low (x+q*t) = x := by
    unfold low high
    rw [r1b_high hq hx,add_sub_cancel_right]
  subst q
  symm
  unfold blockProd Pbox
  rw [← prod_product']
  refine prod_nbij'
    (fun u => (u.2.1+(p:ℤ)^k*u.1.1,u.2.2+(p:ℤ)^k*u.1.2))
    (fun z => ((high z.1,high z.2),(low z.1,low z.2))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨i,j⟩,⟨x,y⟩⟩ h
    obtain ⟨⟨hi,hj⟩,⟨hx,hy⟩,hz⟩ : (i ∈ Ico a b ∧ j ∈ Ico c d) ∧
      (x ∈ Icc 1 ((p:ℤ)^k) ∧ y ∈ Icc 1 ((p:ℤ)^k)) ∧ ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y) := by
      simpa only [tiles,block,mem_product,mem_filter] using h
    simp only [ubox,box,mem_filter,mem_product,r1b_digit hq,r1b_high hq hx,r1b_high hq hy,
      r1b_translate_iff hk]
    exact ⟨⟨hi,hj⟩,hz⟩
  · rintro ⟨x,y⟩ h
    simp only [ubox,box,mem_filter,mem_product,r1b_digit hq] at h
    simp only [tiles,block,mem_product,mem_filter,hd]
    exact ⟨h.1,⟨r1b_low hq x,r1b_low hq y⟩,h.2⟩
  · rintro ⟨⟨i,j⟩,⟨x,y⟩⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_product.mp h).2).1
    simp only [hl x hx,hl y hy,high,r1b_high hq hx,r1b_high hq hy]
  · rintro ⟨x,y⟩ _
    simp only [low,sub_add_cancel]

/- One scale transition. The common factor cancels by exhibiting a quotient at the next scale. -/
def rect (q a b c d : ℤ) := box (q*(a-c)) (q*a) (q*(b-d)) (q*b)
def shifts (a b c d : ℤ) := tiles (a-c) a (b-d) b

theorem r1b_rect_card (q a b c d : ℤ) :
    (rect q a b c d).card = (rect q c d c d).card := by
  simp [rect,box,card_product,Int.card_Ioc,mul_sub]

theorem r1b_shifts_card (a b c d : ℤ) :
    (shifts a b c d).card = (shifts c d c d).card := by
  simp [shifts,tiles,card_product,Int.card_Ico]

theorem r1b_level (T N : ℤ) (p : ℕ) (hp : p.Prime) (j : ℕ) (a b c d : ℤ) :
    Pbox T N (rect ((p:ℤ)^(j+1)) a b c d) =
      (p:K T N)^(rect ((p:ℤ)^j) c d c d).card * Pbox T N (rect ((p:ℤ)^j) a b c d) *
        ∏ t ∈ shifts a b c d, blockProd T N p (j+1) t := by
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv (x : ℤ) : ((p:ℤ)^(j+1)*x)/p = (p:ℤ)^j*x := by
    rw [pow_succ',mul_assoc,Int.mul_ediv_cancel_left _ hp0]
  rw [rect,r1b_split T N p hp,r1b_tile p (j+1) hp (by omega)]
  simp only [hdiv]
  rw [← r1b_rect_card ((p:ℤ)^j) a b c d]
  rfl

theorem r1b_compare (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (j : ℕ)
    (a b c d : ℤ) (x : K T N) (hx : PIK p 0 x)
    (he : Pbox T N (rect ((p:ℤ)^j) a b c d) = Pbox T N (rect ((p:ℤ)^j) c d c d) * x) :
    ∃ y : K T N, PIK p (3*(j+1)) (y-x) ∧
      Pbox T N (rect ((p:ℤ)^(j+1)) a b c d) =
        Pbox T N (rect ((p:ℤ)^(j+1)) c d c d) * y := by
  let f := blockProd T N p (j+1)
  let U := ∏ t ∈ shifts a b c d, f t
  let V := ∏ t ∈ shifts c d c d, f t
  obtain ⟨w,hw,hv⟩ := r1b_blocks_unit T N p hp h3 hin (j+1) (by omega) (shifts c d c d)
  change V * w = 1 at hv
  have h : PIK p (3*(j+1)) (U-V) := r1b_blocks_cong T N p hp h3 hin (j+1) (by omega)
    _ _ (r1b_shifts_card a b c d)
  refine ⟨x*U*w,?_,?_⟩
  · rw [show x*U*w-x = (U-V)*x*w by
          calc
            _ = x*U*w - x*(V*w) := by rw [hv,mul_one]
            _ = _ := by ring]
    exact r1b_PIK_mul (n:=0) hp (r1b_PIK_mul (n:=0) hp h hx) hw
  · rw [r1b_level T N p hp,r1b_level T N p hp j c d c d,he]
    change _ * (_ * x) * U = _ * _ * V * (x*U*w)
    conv_lhs => rw [← mul_one (_ * U),← hv]
    ac_rfl

theorem r1q_scaled_ratio (T N : ℤ) (hd : ¬ IsSquare (T ^ 2 - 4 * N)) (p j A B C D : ℕ)
    (x : K T N) (h : Pbox T N (rect ((p:ℤ)^j) A B C D) =
      Pbox T N (rect ((p:ℤ)^j) C D C D) * x) :
    toK T N (R T N (p^j*A) (p^j*B) (p^j*C) (p^j*D)) = x := by
  apply r1q_ratio T N hd
  simpa only [rect,mul_sub,sub_self,mul_zero,Nat.cast_mul,Nat.cast_pow] using h

/- The argument works for primes above three and all natural rectangle parameters. -/
theorem r1q_congruence (T N : ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hd : ¬ IsSquare (T ^ 2 - 4 * N)) (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    (j A B C D : ℕ) :
    PIK p (3*(j+1)) (toK T N (R T N (p^(j+1)*A) (p^(j+1)*B) (p^(j+1)*C) (p^(j+1)*D)) -
      toK T N (R T N (p^j*A) (p^j*B) (p^j*C) (p^j*D))) := by
  obtain ⟨x,hx,he⟩ := r1b_integral T N p hp hin ((p:ℤ)^j*A) ((p:ℤ)^j*B)
    ((p:ℤ)^j*C) ((p:ℤ)^j*D) (by positivity) (by positivity)
  have h : Pbox T N (rect ((p:ℤ)^j) A B C D) =
      Pbox T N (rect ((p:ℤ)^j) C D C D) * x := by
    simpa only [rect,mul_sub,sub_self,mul_zero] using he
  obtain ⟨y,hy,hy'⟩ := r1b_compare T N p hp h3 hin j A B C D x hx h
  rw [r1q_scaled_ratio T N hd p (j+1) A B C D y hy',r1q_scaled_ratio T N hd p j A B C D x h]
  exact hy

theorem full_result : Conj := by
  intro T N p hp h5 hd hin k A B C D hk _ _ _ _
  cases k with
  | zero => omega
  | succ j =>
    have h := r1q_congruence T N p hp (by omega) hd hin j A B C D
    exact ⟨C63.r1_PI_PDvd hp h.1,C63.r1_PI_PDvd hp h.2⟩
end CalderonQuad64
