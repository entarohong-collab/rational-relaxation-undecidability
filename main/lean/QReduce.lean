import QReduceHull
import QMapEval

/-! A bijection of the world lattice with independent integer coordinates.
Both translations preserve every row value at every lattice point. -/
namespace QGrid
open QChart QCube QPacket Deletion

set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {L W J : Type} [Fintype L] [Fintype W] [Fintype J]
    [DecidableEq L] [DecidableEq W] [DecidableEq J]

namespace Deletion

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The affine constant is multiplied by the sum of all selectors. -/
theorem extend (l : L) (f : Q21.Form (Dim l W C J)) :
    ∃ P : Physical L W C J, ∀ x, Q21.value f x = slack P (up l x 1) (clock l x) := by
  let g : Plane L W C J := {
    toFun := fun z => f.1 * ((∑ m, z (sel m) : ℤ) : ℚ) +
      ∑ i : {o : Ix L W C J // o ≠ sel (.inl l)}, f.2 (.inl i) * (z i.val : ℚ)
    map_zero' := by simp
    map_add' := by
      intro z u
      simp only [Pi.add_apply, Finset.sum_add_distrib, Int.cast_add, mul_add]
      ring }
  refine ⟨(g, fun i => f.2 (.inr i)), fun x => ?_⟩
  rw [Q21.value, Fintype.sum_sum_type]
  have he (i : {o : Ix L W C J // o ≠ sel (.inl l)}) :
      up l x 1 i.val = x (.inl i) := up_other l x 1 i.val i.property
  simp only [slack, g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, up_sum, Int.cast_one,
    mul_one, he, timer, clock, add_assoc]

/-- Restrict an arbitrary additive physical row to the integral affine section. -/
theorem restrict (l : L) (P : Physical L W C J) :
    ∃ f : Q21.Form (Dim l W C J), ∀ x, Q21.value f x = slack P (up l x 1) (clock l x) := by
  let _ : DecidableEq (Dim l W C J) := Classical.decEq _
  let g : (Dim l W C J → ℤ) →+ ℚ := {
    toFun := fun x => slack P (up l x 0) (clock l x)
    map_zero' := by simp [slack, up_zero, timer, clock]
    map_add' := by
      intro x y
      have hu : up l (x + y) 0 = up l x 0 + up l y 0 := by
        simpa only [zero_add] using up_add l x y 0 0
      simp only [hu, slack, map_add, timer, clock, Pi.add_apply, Int.cast_add,
        mul_add, Finset.sum_add_distrib]
      ring }
  refine ⟨(P.1 (up l 0 1), fun i => g (Pi.single i 1)), fun x => ?_⟩
  have hu : up l x 1 = up l 0 1 + up l x 0 := by
    simpa only [zero_add, add_zero] using up_add l 0 x 1 0
  change P.1 (up l 0 1) + (∑ i, g (Pi.single i 1) * (x i : ℚ)) = _
  rw [← Coordinates.expand g x, hu]
  change P.1 (up l 0 1) + slack P (up l x 0) (clock l x) = _
  rw [slack, slack, map_add, add_assoc]

end Deletion

theorem cut_iff (D : Tests L W J) (l : L) (C K : Type) [Fintype C] [DecidableEq C] :
    (∃ f : K → Q21.Form (Dim l W C J), Q21.cuts (Reduced D l C) f) ↔
      ∃ P : K → Physical L W C J, Exact D P := by
  constructor
  · rintro ⟨f, hf⟩
    choose P hp using fun i => Deletion.extend l (f i)
    refine ⟨P, fun z t hw => ?_⟩
    have h := hf (dropAt l z t)
    simp only [hp, reduced_iff, up_down l z t hw] at h
    exact h
  · rintro ⟨P, hp⟩
    choose f hf using fun i => Deletion.restrict l (P i)
    refine ⟨f, fun x => ?_⟩
    simp only [hf, reduced_iff]
    exact hp _ _ (up_sum l x 1)

theorem reduced_spans (D : Tests L W J) (l : L) (C : Type) [Fintype C] [DecidableEq C]
    (h : ∀ P : Physical L W C J, (∀ z t, X D z t → slack P z t = 0) →
      ∀ z t, slack P z t = 0) : Q21.spans (Reduced D l C) := by
  intro f hf x
  obtain ⟨P, hp⟩ := Deletion.extend l f
  rw [hp]
  apply h
  intro z t hz
  have he := hf (dropAt l z t) ⟨z, t, hz, rfl⟩
  rw [hp, up_down l z t (x_world D z t hz)] at he
  exact he

end QGrid
