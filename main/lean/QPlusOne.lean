import QRetype
import QSpare
import QConstruct
import QReduce
import QReindex

/-! A single additional row is enough for every test list, whether or not
the signs prescribed by the list are feasible. -/
namespace QGrid
open QChart QChart.Retype QCube QPacket QWall

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000

variable {L W C J : Type} [Fintype L] [Fintype W] [Fintype C] [Fintype J]
    [DecidableEq L] [DecidableEq C] [DecidableEq J]

theorem spare_plan (D : Tests L W J) (good : Good D) :
    ∃ U : Physical L W C J, (∀ z t, X D z t → 0 ≤ slack U z t) ∧
      ∃ Q : ℤ, 3 ≤ Q ∧ ∃ P, Plan D Q P (auxiliaryTest D U) := by
  obtain ⟨Z,validZ,rejectZ⟩ := spare (C := C) D
  obtain ⟨U,_,hu⟩ := chart_to_phys D good Z validZ.1
  refine ⟨U,?_,?_⟩
  · rintro _ _ ⟨m,b,r,t,hc,hl,rfl,rfl⟩
    rw [hu]
    exact validZ.2 _ _ _ _ hc hl
  obtain ⟨b,works⟩ := orient D good.2.1
  let E : Tests L W J := ⟨b,D.shift⟩
  obtain ⟨Q,hQ,P,hP⟩ := build_primary (C := C) E works
  refine ⟨Q,hQ,fun i => up (P i),fun i => up_valid D E _ rfl (hP.1 i),?_,?_⟩
  · rintro (h|j) s ok
    · refine ⟨s,?_⟩
      have z := hP.2.1 (.inl h) s
      change score E (P s) (sync J h) (peak s) false 0 < 0 at z
      exact z
    · cases s
      · unfold auxiliaryTest at ok
        rw [hu] at ok
        exact False.elim ((not_lt.mpr ok) (rejectZ j))
      · refine ⟨E.kind j,?_⟩
        rw [at_B D E]
        have z := hP.2.1 (.inr j) (E.kind j)
        simpa [mainSide,auxType,cal] using z
  · intro l v z hv
    apply hP.2.2 l v z
    intro i
    have h := hv i
    exact h

theorem plus_one [Nonempty C] (D : Tests L W J) (good : Good D)
    (supply : ∀ u : Request C L (Aux L C) (Tasks L C J (Caps L W C J)), Nonempty (Book u)) :
    ∃ P : Option (Label C) → Physical L W C J, Exact D P := by
  classical
  obtain ⟨A⟩ := walls (C := C) D good
  obtain ⟨B⟩ := supply (A.wants.request J)
  obtain ⟨U,hU,plan⟩ := spare_plan (C := C) D good
  obtain ⟨P,hP⟩ := realize_guarded D good A B U hU plan
  refine ⟨fun i => Option.elim i U P,fun z t hw => ?_⟩
  rw [← hP z t hw]
  constructor
  · exact fun h => ⟨h none,fun i => h (some i)⟩
  · rintro ⟨hu,h⟩ (_|i)
    · exact hu
    · exact h i

theorem upper [Nonempty C] [DecidableEq W] (D : Tests L W J) (good : Good D)
    (l : L) (supply : ∀ u : Request C L (Aux L C) (Tasks L C J (Caps L W C J)),
      Nonempty (Book u)) :
    Q21.atMost (Reduced D l C) (Fintype.card (Label C) + 1) := by
  have e := Fintype.equivFinOfCardEq (α := Option (Label C)) (Fintype.card_option)
  exact (Q21.same_rows e _).mp ((cut_iff D l C _).mpr (plus_one D good supply))

end QGrid
