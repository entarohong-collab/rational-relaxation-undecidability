import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict tests for weak arithmetic comparisons on positive integer labels. -/

namespace SwitchLogic

def «calc» (mul : Bool) (x y : ℕ) : ℕ := if mul then x * y else x + y

def Upper (mul : Bool) (x y z : ℕ) (u v w : ℝ) : Prop :=
  0 < u ∧ 0 ≤ v ∧ 0 ≤ w ∧
  0 < (x : ℝ) * u - v ∧
  0 < (if mul then (y : ℝ) * v - w else (y : ℝ) * u - w) ∧
  0 < (if mul then w else v + w) - ((z : ℝ) - 1) * u

def Lower (mul : Bool) (x y z : ℕ) (u v w : ℝ) : Prop :=
  0 < u ∧ 0 ≤ v ∧ 0 ≤ w ∧
  0 < (if mul then u - (x : ℝ) * v else v - (x : ℝ) * u) ∧
  0 < (if mul then v - (y : ℝ) * w else w - (y : ℝ) * u) ∧
  0 < (if mul then ((z : ℝ) + 1) * w - u else ((z : ℝ) + 1) * u - v - w)

private theorem sub_one {a b : ℕ} (h : 0 < a * b) :
    ((↑(a * b - 1) : ℝ) + 1) = (a : ℝ) * b := by
  exact_mod_cast (show a * b - 1 + 1 = a * b by omega)

/-- The first two slacks are one. The last slack is at least one. -/
theorem upper_int (mul : Bool) (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z)
    (h : z ≤ «calc» mul x y) : ∃ u v w : ℕ, Upper mul x y z u v w := by
  cases mul
  · change z ≤ x + y at h
    have hc : (z : ℝ) ≤ x + (y : ℝ) := by exact_mod_cast h
    have hv := sub_one (Nat.mul_pos hx (by decide : 0 < 3))
    have hw := sub_one (Nat.mul_pos hy (by decide : 0 < 3))
    refine ⟨3, x * 3 - 1, y * 3 - 1, ?_⟩
    simp only [Upper, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat] at *
    exact ⟨by norm_num, Nat.cast_nonneg _, Nat.cast_nonneg _,
      by linarith only [hv], by linarith only [hw], by linarith only [hc, hv, hw]⟩
  · change z ≤ x * y at h
    have hc : (z : ℝ) ≤ (x : ℝ) * y := by exact_mod_cast h
    let u := y + 2
    let v := x * u - 1
    have hu : 2 ≤ u := by unfold u; omega
    have hvp : 0 < v := by
      have hxu := Nat.mul_le_mul_right u hx
      unfold v
      omega
    have hu' : (u : ℝ) = (y : ℝ) + 2 := by simp [u]
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have hv : (v : ℝ) + 1 = (x : ℝ) * u :=
      sub_one (Nat.mul_pos hx (show 0 < u by omega))
    have hw := sub_one (Nat.mul_pos hy hvp)
    refine ⟨u, v, y * v - 1, hu0, Nat.cast_nonneg _, Nat.cast_nonneg _, ?_, ?_, ?_⟩
    · linarith only [hv]
    · simp only [↓reduceIte]
      linarith only [hw]
    · simp only [↓reduceIte]
      linarith only [mul_le_mul_of_nonneg_right hc hu0.le, hu',
        congrArg (fun a : ℝ => (y : ℝ) * a) hv, hw]

/-- In the product case the construction runs backwards from w. -/
theorem lower_int (mul : Bool) (x y z : ℕ) (hx : 0 < x) (_hy : 0 < y) (_hz : 0 < z)
    (h : «calc» mul x y ≤ z) : ∃ u v w : ℕ, Lower mul x y z u v w := by
  cases mul
  · change x + y ≤ z at h
    have hc : (x : ℝ) + y ≤ (z : ℝ) := by exact_mod_cast h
    refine ⟨3, x * 3 + 1, y * 3 + 1, by norm_num, Nat.cast_nonneg _, Nat.cast_nonneg _,
      ?_, ?_, ?_⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;>
      linarith only [hc]
  · change x * y ≤ z at h
    have hc : (x : ℝ) * y ≤ (z : ℝ) := by exact_mod_cast h
    let w := x + 2
    let v := y * w + 1
    have hw : (0 : ℝ) < w := by
      exact_mod_cast (show 0 < w by unfold w; omega)
    have hv : (v : ℝ) = (y : ℝ) * w + 1 := by simp [v]
    have hw' : (w : ℝ) = (x : ℝ) + 2 := by simp [w]
    refine ⟨x * v + 1, v, w, ?_, Nat.cast_nonneg _, hw.le, ?_, ?_, ?_⟩
    · exact_mod_cast (show 0 < x * v + 1 by omega)
    · simp only [↓reduceIte]
      push_cast
      linarith
    · simp only [↓reduceIte]
      linarith only [hv]
    · simp only [↓reduceIte]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hc hw.le, hw',
        congrArg (fun a : ℝ => (x : ℝ) * a) hv]

theorem upper_iff (mul : Bool) (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (∃ u v w : ℝ, Upper mul x y z u v w) ↔ z ≤ «calc» mul x y := by
  constructor
  · rintro ⟨u, v, w, hu, _, _, h₁, h₂, h₃⟩
    by_contra! h
    have gap : ((«calc» mul x y : ℕ) : ℝ) + 1 ≤ z := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    have hc := mul_le_mul_of_nonneg_right gap hu.le
    cases mul <;> simp only [«calc», Bool.false_eq_true, ↓reduceIte, Nat.cast_mul,
      Nat.cast_add] at hc h₂ h₃
    · linarith only [hc, h₁, h₂, h₃]
    · linarith only [hc, mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg y), h₂, h₃]
  · intro h
    obtain ⟨u, v, w, h'⟩ := upper_int mul x y z hx hy hz h
    exact ⟨u, v, w, h'⟩

theorem lower_iff (mul : Bool) (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (∃ u v w : ℝ, Lower mul x y z u v w) ↔ «calc» mul x y ≤ z := by
  constructor
  · rintro ⟨u, v, w, hu, _, hw, h₁, h₂, h₃⟩
    by_contra! h
    have gap : (z : ℝ) + 1 ≤ ((«calc» mul x y : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    cases mul <;> simp only [«calc», Bool.false_eq_true, ↓reduceIte, Nat.cast_mul,
      Nat.cast_add] at gap h₁ h₂ h₃
    · linarith only [mul_le_mul_of_nonneg_right gap hu.le, h₁, h₂, h₃]
    · linarith only [mul_le_mul_of_nonneg_right gap hw, h₁,
        mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg x), h₃]
  · intro h
    obtain ⟨u, v, w, h'⟩ := lower_int mul x y z hx hy hz h
    exact ⟨u, v, w, h'⟩

end SwitchLogic
