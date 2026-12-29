import QRationalLinesBasis
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Prod

/-! A common rational-valued functional preserving all integer cuts on finitely many lines. -/
namespace Q21
namespace LineSigns

theorem threshold {p v : ℝ} {k : ℤ}
    (lo : p + ((k - 1 : ℤ) : ℝ) * v < 0) (hi : 0 ≤ p + (k : ℝ) * v)
    (z : ℤ) : 0 ≤ p + (z : ℝ) * v ↔ k ≤ z := by
  have hv : 0 ≤ v := by
    push_cast at lo
    linarith
  constructor
  · intro hz
    by_contra! lt
    have h : (z : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt lt
    exact (not_le.mpr lo) (hz.trans (add_le_add_right (mul_le_mul_of_nonneg_right h hv) _))
  · intro h
    have he : (k : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
    exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_right he hv) _)

theorem image (g : ℝ →ₗ[ℚ] ℚ) (p v : ℝ) (z : ℤ) :
    0 ≤ g (p + (z : ℝ) * v) ↔ 0 ≤ (g p : ℝ) + (z : ℝ) * (g v : ℝ) := by
  rw [← zsmul_eq_mul, map_add, map_zsmul, zsmul_eq_mul, ← Rat.cast_nonneg (K := ℝ)]
  push_cast
  rfl

theorem oriented (g : ℝ →ₗ[ℚ] ℚ) (p v : ℝ) (hv : 0 ≤ v)
    (lo : 0 ≤ p + ((⌈-p / v⌉ - 1 : ℤ) : ℝ) * v ↔
      0 ≤ g (p + ((⌈-p / v⌉ - 1 : ℤ) : ℝ) * v))
    (hi : 0 ≤ p + (⌈-p / v⌉ : ℝ) * v ↔ 0 ≤ g (p + (⌈-p / v⌉ : ℝ) * v))
    (z : ℤ) : 0 ≤ p + (z : ℝ) * v ↔ 0 ≤ g (p + (z : ℝ) * v) := by
  rcases hv.eq_or_lt with h | h
  · subst v
    simpa using hi
  have cut (j : ℤ) : 0 ≤ p + (j : ℝ) * v ↔ ⌈-p / v⌉ ≤ j := by
    rw [Int.ceil_le, div_le_iff₀ h]
    constructor <;> intro h' <;> linarith only [h']
  rw [cut, image]
  rw [cut, image] at lo hi
  exact (threshold (lt_of_not_ge (mt lo.mpr (by omega))) (hi.mp le_rfl) z).symm

end LineSigns

/-- The same map works for all lines and all integer positions, including roots. -/
theorem rational_lines {A : Type} [Fintype A] (p v : A → ℝ) :
    ∃ g : ℝ →ₗ[ℚ] ℚ, ∀ i (z : ℤ), 0 ≤ p i + (z : ℝ) * v i ↔
      0 ≤ g (p i + (z : ℝ) * v i) := by
  let d (i : A) := |v i|
  let k (i : A) := ⌈-p i / d i⌉
  let x (u : A × Bool) := p u.1 + ((if u.2 then k u.1 else k u.1 - 1 : ℤ) : ℝ) * d u.1
  obtain ⟨g, hg⟩ := rational_signs x
  refine ⟨g, fun i z => ?_⟩
  have h := LineSigns.oriented g (p i) (d i) (abs_nonneg _) (hg (i, false)) (hg (i, true))
  unfold d at h
  rcases le_total 0 (v i) with hi | hi
  · rw [abs_of_nonneg hi] at h
    exact h z
  · rw [abs_of_nonpos hi] at h
    simpa only [Int.cast_neg, neg_mul_neg] using h (-z)

end Q21
