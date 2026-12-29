import QWallOnlyCal
import QWallOnlySync

/-! Classification of all integer solutions of the projection inequalities. -/
namespace QWall
open QChart QGrid QCube QPacket Projection

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype J]
  [DecidableEq L] [DecidableEq C] [DecidableEq J]

theorem only (D : Tests L W J) (e : J → W) (M : ℤ) (z : Ground L W C J)
    (hw : World z) (hv : ∀ i, 0 ≤ QWall.val D e M z i) :
    ∃ (m : Mode L C J) (b : Cube C) (r : Bool), Chart m b r ∧ z = point D m b r := by
  have p := facts_of_bounds hv
  obtain ⟨m,hm⟩ := Projection.select p hw
  rcases m with l | h | j
  · obtain ⟨b,hb⟩ := gate_case p l hm
    exact ⟨.inl l,b,false,.inl rfl,hb⟩
  · exact ⟨sync J h,sync_case p h hm⟩
  · exact ⟨cal L C j,cal_case p j hm⟩

end QWall
