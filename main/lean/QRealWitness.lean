import QSample
import QReal
import QMinimum

/-! The restriction of a real relaxation to all sites used by the decoder
has a rational realization with the same number of rows. -/
namespace QGrid
open QChart QCube QPacket Q21

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype W] [Fintype J]
    [DecidableEq L] [DecidableEq C] [DecidableEq W] [DecidableEq J]

def Reads (D : Tests L W J) (l : L) {K : Type} (g : K → Form (Dim l W C J)) : Prop :=
  ∀ m b r t, Chart m b r → Reading m t →
    ((∀ i, 0 ≤ value (g i) (dropAt l (point D m b r) (times D m r t))) ↔ Listed m b r t)

theorem line_witness (D : Tests L W J) (good : Good D) (l : L) {k : ℕ}
    (h : rAtMost (Reduced D l C) k) :
    ∃ g : Fin k → Form (Dim l W C J), Reads D l g := by
  classical
  obtain ⟨f,hf⟩ := h
  let A := Mode L C J × Cube C × Bool
  let p : A → Dim l W C J → ℤ := fun a =>
    dropAt l (point D a.1 a.2.1 a.2.2) (times D a.1 a.2.2 0)
  let v : A → Dim l W C J → ℤ := fun a =>
    dropAt l 0 (match a.1 with
      | .inl j => Pi.single j 1
      | .inr _ => 0)
  obtain ⟨g,hg⟩ := transfer f p v
  refine ⟨g,fun m b r t hc ht => ?_⟩
  have pos : ∃ z : ℤ, dropAt l (point D m b r) (times D m r t) =
      p (m,b,r) + z • v (m,b,r) := by
    rcases ht with rfl | ⟨j,z,rfl,rfl⟩
    · exact ⟨0,by simp [p]⟩
    · refine ⟨z,?_⟩
      funext o
      rcases o with i|i
      · simp [p,v,dropAt]
      · by_cases eq : i = j
        · subst i
          simp [p,v,dropAt,times]
        · simp [p,v,dropAt,times,Pi.single_eq_of_ne eq]
  obtain ⟨z,hz⟩ := pos
  rw [hz]
  have cv : (∀ i, 0 ≤ value (g i) (p (m,b,r) + z • v (m,b,r))) ↔
      (∀ i, 0 ≤ rvalue (f i) (p (m,b,r) + z • v (m,b,r))) :=
    forall_congr' fun i => (hg i (m,b,r) z).symm
  rw [cv,hf,← hz,Deletion.reduced_iff,Deletion.up_down _ _ _ (world_point D m b r)]
  exact X_iff D good _ _ _ _ hc

theorem real_lower (D : Tests L W J) (good : Good D) (l : L) {k : ℕ}
    (h : rAtMost (Reduced D l C) k) :
    Fintype.card (Label C) ≤ k := by
  obtain ⟨g,hg⟩ := line_witness D good l h
  apply minimum_rows D l g
  intro b
  have read := hg (.inl l) b false 0 (.inl rfl) (.inl rfl)
  have eq : times D (gate C J l) false 0 = 0 := by funext i; simp [times]
  rw [eq] at read
  simpa [Listed] using read

theorem real_decode [Nonempty C] (D : Tests L W J) (good : Good D) (l : L)
    (h : rAtMost (Reduced D l C) (Fintype.card (Label C))) :
    Solvable D := by
  let : Nonempty L := ⟨l⟩
  obtain ⟨g,hg⟩ := line_witness D good l h
  let e := Fintype.equivFin (Label C)
  choose P hp using fun i => Deletion.extend l (g (e i))
  choose F hf using fun i => phys_to_chart D (P i)
  apply decode_sampled D good F (fun i => (hf i).1)
  intro m b r t hc ht
  have vals (i : Label C) :
      value (g (e i)) (dropAt l (point D m b r) (times D m r t)) = score D (F i) m b r t := by
    rw [hp,Deletion.up_down _ _ _ (world_point D m b r)]
    exact (hf i).2.2 _ _ _ _
  have he := hg m b r t hc ht
  rw [← e.forall_congr_right] at he
  simpa only [vals] using he

end QGrid
