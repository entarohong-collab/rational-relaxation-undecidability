import QMapEval
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

/-! An exact penalty for finitely many integer inequalities. The multiplier does
not depend on the lattice point being tested. -/
namespace QGrid

variable {I R : Type} [Fintype I] [Fintype R]

theorem amplify (G : R → ((I → ℤ) →+ ℤ)) (b : R → ((I → ℤ) →+ ℚ))
    (W : (I → ℤ) → Prop)
    (hb : ∃ K : ℤ, 0 ≤ K ∧ ∀ z N, W z → 1 ≤ N → (∀ i, -N ≤ G i z) →
      ∀ x, |z x| ≤ K * N) :
    ∃ T : ℚ, 0 ≤ T ∧ ∀ z, W z → (∀ i, 0 ≤ b i z + T * (G i z : ℚ)) →
      ∀ i, 0 ≤ G i z := by
  classical
  obtain ⟨K,hK,bound⟩ := hb
  let price (r : R) := ∑ i : I, |b r (Pi.single i 1)|
  have nn (r : R) : 0 ≤ price r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let A := ∑ r, price r
  have hn : 0 ≤ A := Finset.sum_nonneg fun r _ => nn r
  have hk : (0 : ℚ) ≤ K := by exact_mod_cast hK
  refine ⟨A * K + 1, add_nonneg (mul_nonneg hn hk) zero_le_one, ?_⟩
  intro z hz hh r
  by_contra! bad
  obtain ⟨m,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun i => G i z)
    ⟨r,Finset.mem_univ _⟩
  have hm (i) : G m z ≤ G i z := hmin i (Finset.mem_univ _)
  let N := -G m z
  have low : 1 ≤ N := by have := hm r; unfold N; omega
  have cut := bound z N hz low (fun i => by simpa [N] using hm i)
  have pos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have size (i) : |(z i : ℚ)| ≤ (K : ℚ) * N := by exact_mod_cast cut i
  have ceiling : price m ≤ A :=
    Finset.single_le_sum (f := price) (fun i _ => nn i) (Finset.mem_univ m)
  have pay : b m z ≤ A * K * N := by
    rw [Coordinates.expand (b m) z]
    calc
      _ ≤ ∑ i : I, |b m (Pi.single i 1)| * ((K : ℚ) * N) := by
          apply Finset.sum_le_sum
          intro i _
          apply (le_abs_self _).trans
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (size i) (abs_nonneg _)
      _ = price m * ((K : ℚ) * N) := by rw [← Finset.sum_mul]
      _ ≤ _ := by
        rw [mul_assoc A]
        exact mul_le_mul_of_nonneg_right ceiling (mul_nonneg hk pos.le)
  have neg : (G m z : ℚ) = -(N : ℚ) := by simp [N]
  have paid := hh m
  rw [neg] at paid
  linarith only [paid,pay,pos]

end QGrid

