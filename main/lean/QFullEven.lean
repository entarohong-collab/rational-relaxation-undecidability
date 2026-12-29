import QFullChart
import Mathlib.Tactic.Linarith

/-! Coefficients obtained from the vertices of even weight. -/
namespace QGrid.Recover
open QChart QCube QPacket
noncomputable section
open scoped Classical

variable {L W C J : Type} [DecidableEq L] [DecidableEq C] [DecidableEq J]
    [Fintype C] (D : Tests L W J)

def coef (p : Plane L W C J) (i : Ix L W C J) : ℚ := p (Pi.single i 1)

omit [Fintype C] in
theorem at_one (p : Plane L W C J) (i : Ix L W C J) (z : ℤ) :
    p (Pi.single i z) = coef p i * (z : ℚ) := by
  have aux : (Pi.single i z : Ground L W C J) = z • (Pi.single i (1:ℤ) : Ground L W C J) := by
    funext j
    by_cases e : j = i <;> simp [e]
  rw [aux,map_zsmul, zsmul_eq_mul, mul_comm]
  rfl

private theorem evaluate_sum {A I : Type} [Fintype I] (f : I → A → ℤ) (u : A) :
    (∑ i, f i) u = ∑ i, f i u := by
  let h : (A → ℤ) →+ ℤ := ⟨⟨fun a => a u,rfl⟩,fun _ _ => rfl⟩
  exact map_sum h f Finset.univ

theorem decompose (m : Mode L C J) (b : Cube C) :
    point D m b false = Pi.single (sel m) 1 +
    ∑ i, Pi.single (address D m i) (Zval (b i)) := by
  funext j
  rcases m with l | (h|e) <;>
    rcases j with m' | (⟨k,i⟩| (⟨a,u⟩| (c| (v| (j|w))))) <;>
    simp [point, address,Pi.single_apply,evaluate_sum,Fintype.sum_sum_type,
      Zval]
  · simp only [eq_comm]
  · by_cases e : k = l
    · subst k
      rcases i with (_|_)|c <;> simp
    · simp [e,Ne.symm e]
  · simp only [eq_comm]
  · cases u <;> simp [show a = h ↔ h = a from eq_comm]
  · simp only [eq_comm]
  · simp only [eq_comm]
  · simp only [eq_comm]

def pair (i j : Bit C) : Cube C :=
  fun k => if k = i then true else decide (k = j)

theorem pair_weight (i j : Bit C) (e : i ≠ j) : weight (pair i j) = 2 := by
  unfold weight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : (∑ k ∈ Finset.univ.erase i, if pair i j k then 1 else 0 : ℕ) =
      ∑ k ∈ Finset.univ.erase i, if k = j then (1:ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [pair,(Finset.mem_erase.mp hk).1]
  rw [h]
  simp [pair,Ne.symm e]

theorem pair_eval (p : Plane L W C J) (m : Mode L C J) (i j : Bit C) (e : i ≠ j) :
    p (point D m (pair i j) false) =
      coef p (sel m) + (coef p (address D m i) + coef p (address D m j)) := by
  rw [decompose, map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : (∑ k ∈ Finset.univ.erase i,
      p (Pi.single (address D m k) (Zval (pair i j k)))) = coef p (address D m j) := by
    rw [Finset.sum_eq_single j]
    · simp [coef,pair,Zval]
    · intro k hk nk
      simp [pair,(Finset.mem_erase.mp hk).1,nk,Zval]
    · simp [Ne.symm e]
  rw [h]
  simp [coef,pair,Zval]

omit [DecidableEq C] [Fintype C] in
theorem kill_bits (c : C) (a : Bit C → ℚ)
    (h : ∀ i j, i ≠ j → a i + a j = 0) : ∀ i, a i = 0 := by
  have ab := h (.inl false) (.inl true) (by simp)
  have ax := h (.inl false) (.inr c) (by simp)
  have bx := h (.inl true) (.inr c) (by simp)
  rintro ((_ | _)|j)
  · linarith
  · linarith
  · linarith [h (.inl false) (.inr j) (by simp)]

end
end QGrid.Recover
