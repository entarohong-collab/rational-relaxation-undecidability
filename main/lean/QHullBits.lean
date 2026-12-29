import QGrid
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Integral averages of binary selectors and of a single time segment. -/
namespace QGrid.Mixture
open QChart QCube QPacket

variable {I : Type} [Fintype I] {p : I → ℝ}

omit [Fintype I] in
private theorem pointwise {f g : I → ℤ} (hn : ∀ i, 0 ≤ p i)
    (le : ∀ i, 0 < p i → f i ≤ g i) (i : I) :
    p i * (f i : ℝ) ≤ p i * (g i : ℝ) := by
  rcases (hn i).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast le i h) h.le

theorem box {v : ℤ} {x : I → ℤ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hv : (v : ℝ) = ∑ i, p i * (x i : ℝ)) {a b : ℤ}
    (hx : ∀ i, 0 < p i → a ≤ x i ∧ x i ≤ b) : a ≤ v ∧ v ≤ b := by
  have l := pointwise (f := fun _ => a) (g := x) hn (fun i h => (hx i h).1)
  have u := pointwise (f := x) (g := fun _ => b) hn (fun i h => (hx i h).2)
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => l i)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => u i)
  rw [← hv,← Finset.sum_mul,hs,one_mul] at hl hu
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem fixed {v a : ℤ} {x : I → ℤ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hv : (v : ℝ) = ∑ i, p i * (x i : ℝ))
    (hx : ∀ i, 0 < p i → x i = a) : v = a := by
  have h := box hn hs hv (a := a) (b := a) (fun i hi => (hx i hi) ▸ ⟨le_rfl,le_rfl⟩)
  exact le_antisymm h.2 h.1

theorem binary {v : ℤ} {x : I → ℤ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hv : (v : ℝ) = ∑ i, p i * (x i : ℝ))
    (hx : ∀ i, 0 < p i → 0 ≤ x i ∧ x i ≤ 1) (j : I) (hj : 0 < p j) : x j = v := by
  have h := box hn hs hv hx
  have s : ∑ i, p i * (x i : ℝ) = ∑ i, p i * (v : ℝ) := by
    rw [← Finset.sum_mul,hs,one_mul,hv]
  rcases (show v = 0 ∨ v = 1 by omega) with h0|h1
  · have le := pointwise (f := fun _ => v) (g := x) hn (fun i hi => h0.symm ▸ (hx i hi).1)
    by_contra bad
    have l : (v:ℝ) < x j := by exact_mod_cast (show v < x j by have := hx j hj; omega)
    exact (ne_of_lt (Finset.sum_lt_sum (s := Finset.univ) (fun i _ => le i)
      ⟨j,Finset.mem_univ j,mul_lt_mul_of_pos_left l hj⟩)) s.symm
  · have le := pointwise (f := x) (g := fun _ => v) hn (fun i hi => h1.symm ▸ (hx i hi).2)
    by_contra bad
    have l : (x j:ℝ) < v := by exact_mod_cast (show x j < v by have := hx j hj; omega)
    exact (ne_of_lt (Finset.sum_lt_sum (s := Finset.univ) (fun i _ => le i)
      ⟨j,Finset.mem_univ j,mul_lt_mul_of_pos_left l hj⟩)) s

variable {L C J W : Type} [DecidableEq L] [DecidableEq C] [DecidableEq J]

theorem at_bit (D : Tests L W J) (m : Mode L C J) (b : Cube C) (r : Bool) (z : Bit C) :
    point D m b r (address D m z) = Zval (b z) := by
  rcases m with l | (h|j) <;> rcases z with (_|_)|c <;>
    simp [address,point,sw,sy,ct,et,dt]

omit [DecidableEq L] [DecidableEq C] [DecidableEq J] in
theorem peak_parity [Fintype C] (s : Bool) : weight (peak (C := C) s) % 2 = 1 := by
  unfold weight
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  cases s <;> simp [peak]

omit [DecidableEq C] [DecidableEq J] in
theorem flag [Fintype C] (m : Mode L C J) (b : Cube C) (r : Bool) (t : L → ℤ)
    (ch : Chart m b r) (ls : Listed m b r t) : r = decide (weight b % 2 = 1) := by
  rcases ls with ⟨rfl,he,_⟩|⟨rfl,_⟩
  · simp [he]
  rcases ch with h|h
  · contradiction
  have h' : ∃ s, b = peak s := by
    rcases m with l | (u|j)
    · exact False.elim h
    · rcases h with h|h
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  obtain ⟨s,rfl⟩ := h'
  simp [peak_parity]

end QGrid.Mixture
