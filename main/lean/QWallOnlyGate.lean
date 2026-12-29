import QWallOnlyBase

/-! Fixed bits off the active layer and the comparison case. -/
namespace QWall.Projection
open QChart QGrid QCube QPacket

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype J]
  {D : Tests L W J} {e : J → W} {z : Ground L W C J}

theorem trivial_bit (x v : ℤ) (h : 0 ≤ x ∧ x ≤ v) (hv : v = 0) : x = 0 := by omega

theorem no_sign (p : Facts D e z) (off : ∀ j, z (sel (cal L C j)) = 0) :
    (∀ j, z (dt j) = 0) ∧ (∀ b, z (et b) = 0) ∧ ∀ i, 0 ≤ y z i ∧ y z i ≤ room z i := by
  have dt0 (j : J) := trivial_bit _ _ (p.signBit j) (off j)
  have et0 (b : Bool) : z (et b) = 0 := by
    apply trivial_bit _ _ (p.common b)
    simp [Zkind, off]
  exact ⟨dt0, et0, p.narrow (.inr false) (by simp [space, tags, dt0])⟩

variable [DecidableEq L] [DecidableEq C] [DecidableEq J]

theorem active_aux {a : (L × C) ⊕ J} (act : Active z (.inr a)) :
    U z = 1 ∧ (∀ l, z (sel (.inl l)) = 0) ∧ ∀ i, room z i = 0 := by
  unfold Active at act
  refine ⟨by simp [U, act], fun l => by simp [act], ?_⟩
  rintro (l | w) <;> simp [room, act]

theorem gate_case (p : Facts D e z) (l : L) (act : Active z (.inl l)) :
    ∃ b : Cube C, z = point D (.inl l) b false := by
  unfold Active at act
  have ua : U z = 0 := by simp [U, act]
  obtain ⟨dt0,et0,yp⟩ := no_sign p (fun j => by simp [cal, act])
  have lim (k : L) (i : Bit C) :
      0 ≤ z (sw k i) ∧ z (sw k i) ≤ if l = k then 1 else 0 := by
    rcases i with (_ | _ ) | j
    · simpa [y, room, act] using yp (.inl k)
    · simpa [act] using p.second k
    · simpa [xpos, sync, act] using p.xsize (k,j)
  let b : Cube C := fun i => flag (z (sw l i))
  refine ⟨b, ?_⟩
  funext k
  rcases k with m | ⟨k,i⟩ | ⟨h,u⟩ | c | t | j | w
  · exact act m
  · change z (sw k i) = if l = k then Zval (b i) else 0
    have hl := lim k i
    by_cases a : l = k
    · subst k
      simpa [b] using (read_flag (show 0 ≤ z (sw l i) ∧ z (sw l i) ≤ 1 by simpa using hl)).symm
    · simp [a] at hl ⊢
      omega
  · exact trivial_bit _ _ (p.privateBit h u) (by simp [sync,act])
  · exact trivial_bit _ _ (p.tail c) ua
  · exact et0 t
  · exact dt0 j
  · exact trivial_bit _ _ (yp (.inr w)) rfl

end QWall.Projection
