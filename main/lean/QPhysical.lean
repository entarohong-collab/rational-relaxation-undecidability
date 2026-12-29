import QSeen
import QAmplify
import QDecode
import QFullChart
import QMap

/-! The rational system and the finite comparison problem have identical answers.
The reverse construction uses no additional rows for the projection. -/
namespace QGrid
open QChart QPacket QCube

variable {L W C J R : Type}

private def raiseBy (p : Physical L W C J) (G : Band L W C J) (T : ℚ) : Physical L W C J :=
  (⟨⟨fun z => p.1 z + T * (G z : ℚ), by simp⟩,
    fun x y => by simp [mul_add]; ring⟩, p.2)

variable [Fintype L] [Fintype W] [Fintype C] [Fintype J]
  [DecidableEq L] [DecidableEq C] [DecidableEq J]

omit [Fintype W] [Fintype C] [Fintype J] [DecidableEq L] [DecidableEq C] [DecidableEq J] in
private theorem raise_slack (p : Physical L W C J) (G : Band L W C J) (T : ℚ)
    (z : Ground L W C J) (t : L → ℤ) :
    slack (raiseBy p G T) z t = slack p z t + T * (G z : ℚ) := by
  change p.1 z + T * (G z : ℚ) + timer p.2 t = p.1 z + timer p.2 t + _
  ring

omit [Fintype W] in
private theorem surcharge {D : Tests L W J} (A : Clip D C R)
    (B : Book (A.wants.request J)) :
    ∃ G : Label C → Band L W C J, (∀ k, G (wall B k) = A.g k) ∧
      (∀ i m b r, Chart m b r → 0 ≤ G i (point D m b r)) ∧
      ∀ i m b r, Seen B D m b r i → G i (point D m b r) = 0 := by
  classical
  have obtainBand (i : Label C) :
      ∃ g : Band L W C J, (∀ k, wall B k = i → g = A.g k) ∧
        (∀ m b r, Chart m b r → 0 ≤ g (point D m b r)) ∧
        ∀ m b r, Seen B D m b r i → g (point D m b r) = 0 := by
    by_cases h : ∃ k, wall B k = i
    · obtain ⟨k,rfl⟩ := h
      refine ⟨A.g k,?_,fun m b r ch => A.keep m b r ch k,?_⟩
      · intro j eq
        exact congrArg A.g (Sum.inl.inj (B.job.injective eq)).symm
      · intro m b r hi
        obtain ⟨rfl,hk⟩ := hi k rfl
        exact A.tight k m b hk
    · exact ⟨0,fun k e => (h ⟨k,e⟩).elim,fun _ _ _ _ => le_rfl,fun _ _ _ _ => rfl⟩
  choose G h using obtainBand
  exact ⟨G,fun k => (h _).1 k rfl,fun i => (h i).2.1,fun i => (h i).2.2⟩

def auxiliaryTest (D : Tests L W J) (U : Physical L W C J)
    (a : (L × C) ⊕ J) (b : Cube C) : Prop :=
  0 ≤ slack U (point D (.inr a) b false) (times D (.inr a) false 0)

theorem realize_guarded [Fintype R] [Nonempty C] (D : Tests L W J) (good : Good D)
    (A : Clip D C R) (B : Book (A.wants.request J))
    (U : Physical L W C J) (inc : ∀ z t, X D z t → 0 ≤ slack U z t)
    (plan : ∃ Q : ℤ, 3 ≤ Q ∧ ∃ P, Plan D Q P (auxiliaryTest D U)) :
    ∃ P : Label C → Physical L W C J, ∀ z t, World z →
      ((0 ≤ slack U z t ∧ ∀ i, 0 ≤ slack (P i) z t) ↔ X D z t) := by
  classical
  obtain ⟨Q,F,hF⟩ := assign B D good _ plan
  choose P hp using fun i => chart_to_phys D good (F i) (hF.valid i).1
  obtain ⟨G,hg,keep,tight⟩ := surcharge A B
  obtain ⟨T,ht,force⟩ := amplify A.g (fun k => (P (wall B k)).1) World A.bounded
  refine ⟨fun i => raiseBy (P i) (G i) T,?_⟩
  intro z t hw
  simp only [raise_slack]
  constructor
  · rintro ⟨hu,hh⟩
    have hv := force z hw (fun k => by
      have h := hh (wall B k)
      have idle : (P (wall B k)).2 = 0 := (hp _).1.trans (hF.idle k)
      simpa [slack,timer,idle,hg] using h)
    obtain ⟨m,b,r,ch,rfl⟩ := A.only z hw hv
    let u := t - times D m r 0
    have ht' : t = times D m r u := by
      funext i
      simp [times,u]
    refine ⟨m,b,r,u,ch,listed_of_seen B hF m b r u ch ?_ ?_,rfl,ht'⟩
    · rintro a rfl rfl he
      rw [ht',he] at hu
      exact hu
    intro i hi
    have h := hh i
    rw [ht', (hp i).2, tight i m b r hi] at h
    simpa using h
  · intro h
    refine ⟨inc z t h,?_⟩
    obtain ⟨m,b,r,u,ch,hl,rfl,rfl⟩ := h
    intro i
    rw [(hp i).2]
    exact add_nonneg ((hF.valid i).2 m b r u ch hl)
      (mul_nonneg ht (by exact_mod_cast keep i m b r ch))

theorem realize [Fintype R] [Nonempty C] (D : Tests L W J) (good : Good D)
    (A : Clip D C R) (B : Book (A.wants.request J)) (sol : Solvable D) :
    ∃ P : Label C → Physical L W C J, Exact D P := by
  obtain ⟨Q,hQ,P,pr⟩ := build_primary (C := C) D sol
  have yes (z t) : 0 ≤ slack (0 : Physical L W C J) z t := by simp [slack,timer]
  obtain ⟨F,hF⟩ := realize_guarded D good A B 0 (fun z t _ => yes z t)
    ⟨Q,hQ,P,all_plan D Q P _ pr⟩
  refine ⟨F,fun z t hw => ?_⟩
  simpa only [yes z t, true_and] using hF z t hw

theorem decode_exact [Nonempty L] [Nonempty C] (D : Tests L W J) (good : Good D)
    (P : Label C → Physical L W C J) (hp : Exact D P) : Solvable D := by
  choose F hf using fun i => phys_to_chart D (P i)
  apply decode D good F (fun i => (hf i).1)
  intro m b r t ch
  rw [← X_iff D good m b r t ch, ← hp _ _ (world_point D m b r)]
  exact forall_congr' fun i => by rw [(hf i).2.2]

end QGrid

