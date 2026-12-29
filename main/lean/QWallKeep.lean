import QWallKeepTail
import QWallKeepMove

/-! All the projection inequalities are valid above one finite threshold. -/
namespace QWall
open QGrid QChart QCube QPacket Keeping

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype J]
    [DecidableEq L] [DecidableEq C] [DecidableEq J]
    (D : Tests L W J) (e : J → W)
    (he : ∀ j, (D.shift j).w (e j) = 1 ∨ (D.shift j).w (e j) = -1)

include he in
private theorem own (j : J) (q : Option (Var L W)) (s : Bool) (M : ℤ) :
    0 ≤ val D e M (displaced D j (C := C)) (.inr (.inr (.inr (j,q,s)))) := by
  have h : displaced D j (C := C) (dt j) = 1 := by
    simp [displaced,point,peak,Zval]
  have t : tags (displaced D j (C := C)) = 1 := by
    unfold displaced
    rw [tag]
    simp [peak,Zval]
  have u := selector (C := C) D e j (he j)
  cases q with
  | none => cases s <;> simp [val,u,h,t,bound]
  | some p =>
    obtain ⟨g,r⟩ := moved (C := C) D j p
    cases s <;> simp [val,g,r,u,t,h,bound]

include he in
private theorem covered (m : Mode L C J) (b : Cube C) (r : Bool) (hc : Chart m b r)
    (M : ℤ) (hm : 0 ≤ M)
    (i : Caps L W C J) (a : -val D e 0 (point D m b r) i ≤ M) :
    0 ≤ val D e M (point D m b r) i := by
  rcases i with ⟨k,s⟩|⟨h,i⟩|⟨p,i,s⟩|⟨j,q,s⟩
  · exact hit (bit_bounds D m b r k) s
  · exact extra_tail D m b r hc h i
  · rcases classify D e m b r hc with g|⟨k,t⟩
    · exact add_nonneg (hit (g.1 p) s) (mul_nonneg hm (spaces D m b r i))
    · rw [t] at a ⊢
      simp only [val,paid,mul_one,add_zero] at a ⊢
      omega
  · rcases classify D e m b r hc with g|⟨k,t⟩
    · have nn := mul_nonneg hm (sub_nonneg.mpr (tag_le D m b r j))
      cases q with
      | none =>
        rw [val]
        apply add_nonneg _ nn
        rw [g.2 j]
        exact hit ⟨le_rfl,tag_nn D m b r j⟩ s
      | some p =>
        rw [val]
        apply add_nonneg _ nn
        rw [g.2 j,mul_zero,sub_zero]
        exact hit (g.1 p) s
    · rw [t] at a ⊢
      by_cases eq : k = j
      · subst k
        exact own D e he j q s M
      · simp only [val,off D j k eq,mul_one,add_zero] at a ⊢
        omega

include he in
theorem keep [Fintype W] :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ M : ℤ, B ≤ M →
      ∀ (m : Mode L C J) (b : Cube C) (r : Bool), Chart m b r → ∀ i,
        0 ≤ val D e M (point D m b r) i := by
  classical
  let a (x : Mode L C J × Cube C × Bool × Caps L W C J) :=
    val D e 0 (point D x.1 x.2.1 x.2.2.1) x.2.2.2
  let B := ∑ x, |a x|
  have nb : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B,nb,?_⟩
  intro M hM m b r hc i
  apply covered D e he m b r hc M (nb.trans hM) i
  exact (neg_le_abs (a (m,b,r,i))).trans
    ((Finset.single_le_sum (f := fun x => |a x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (m,b,r,i))).trans hM)

end QWall
