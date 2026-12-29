import QDemo
import QAllocateSharp
import QEntryCount
import QResult

/-! A concrete change of the two exact costs. This example has a decidable
threshold predicate. It does not specify the dimension of the hard family. -/
namespace QDemo
open Q21 QPacket QCube QChart QGrid QGrid.Indexing QWall Fintype

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

abbrev Tail := Fin 12
abbrev SignIx := Fin 6
abbrev Records := Entry Unit Tail SignIx
abbrev Coordinates := Dim () Unit Tail SignIx

theorem data_sizes :
    card Coordinates = 78 ∧ Nat.card Records = 188438 ∧
    card (Label Tail) = 8192 ∧
    card (Tasks Unit Tail SignIx (Caps Unit Unit Tail SignIx)) = 422 := by
  unfold Coordinates Records
  rw [dim_formula, entry_card, QGrid.labels, number_tasks]
  simp only [Tail,SignIx,card_fin,card_unit]
  decide

private theorem supply (u : Request Tail Unit (Aux Unit Tail)
    (Tasks Unit Tail SignIx (Caps Unit Unit Tail SignIx))) : Nonempty (Book u) :=
  allocate_twelve data_sizes.2.2.2.le u

/-- The ordering of the rows of the input table and the coordinate ordering
may be chosen freely, provided that both stay fixed throughout the family. -/
theorem ordered (g : Records ≃ Fin 188438) (e : Coordinates ≃ Fin 78) :
    Sharp (fun n => n = 0) 8192 (fun n i => coords e (item (D n) () (g.symm i))) := by
  classical
  let x := fun n => item (D n) () (C := Tail)
  let k := card (Label Tail)
  have fam : Family (fun n => n = 0) k x := by
    refine ⟨opposite_time Tail,fun n => distinct (D n) (good n) (),fun n => ?_⟩
    unfold x
    rw [all_points]
    have hs : 1 ≤ card Tail := by simp [Tail]
    refine ⟨reduced_spans (D n) () _ (QGrid.full (D n) (good n) hs),
      reduced_hull (D n) () _,?_⟩
    exact (same_rows (Fintype.equivFin (Label Tail)).symm _).trans
      ((cut_iff (D n) () Tail (Label Tail)).trans
        ((construct (D n) (good n) supply).trans (solves n)))
  have sh : Sharp (fun n => n = 0) k x := by
    refine ⟨fam,⟨12,data_sizes.2.2.1⟩,?_,?_⟩
    · obtain ⟨i,hi⟩ := binary (W := Unit) (J := SignIx) () (0 : Tail)
      exact ⟨i,fun n => by unfold x; rw [all_points]; exact hi (D n)⟩
    · intro n
      have cost := (fam.2.2 n).2.2
      unfold x at cost ⊢
      rw [all_points] at cost ⊢
      exact ⟨fun _ h => real_lower (D n) (good n) () h,
        ⟨fun h => (solves n).mp (real_decode (D n) (good n) () h),
          fun h => relax (cost.mpr h)⟩,upper (D n) (good n) () supply⟩
  rw [← data_sizes.2.2.1]
  exact relabel_sharp g e sh

theorem exact_example :
    ∃ x : ℕ → Table 78 188438, Primrec x ∧ Opposite x ∧
      (∀ n, admissible (x n)) ∧
      (∃ i, ∀ n, (fun z => z i) '' Set.range (x n) = ({0,1} : Set ℤ)) ∧
      ∀ n, Both (Set.range (x n)) (if n = 0 then 8192 else 8193) := by
  classical
  let _ : Fintype Records := Fintype.ofInjective code code_inj
  have count := data_sizes.2.1
  rw [Nat.card_eq_fintype_card] at count
  have s := ordered (equivFinOfCardEq count) (equivFinOfCardEq data_sizes.1)
  obtain ⟨pr,opp,valid,_⟩ := family_inputs s.1
  obtain ⟨i,bin⟩ := s.2.2.1
  refine ⟨_,pr,opp,valid,⟨i,fun n => binary_image (s.1.2.2 n).1 i (bin n)⟩,fun n => ?_⟩
  split
  · exact (sharp_values s n).1 ‹n = 0›
  · exact (sharp_values s n).2 ‹n ≠ 0›

end QDemo
