import QConstruct
import QSharp
import QSize
import QFamily
import QFull
import QReduce
import QReindex
import QArithMove
import QDuplicate
import QHard

/-! The order of quantification matters. All dimensions, the numbers of rows
and the lengths of the point lists are chosen before the natural input. -/
namespace Q21
open QPacket QCube QChart QGrid QWall Fintype

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

theorem from_tests {L W J : Type} [Fintype L] [Fintype W] [Fintype J]
    [Nonempty L] (P : ℕ → Prop)
    (D : ℕ → Tests L W J) (good : ∀ n, Good (D n)) (mv : Moves D)
    (hn : ∀ n, Solvable (D n) ↔ P n) (a : ℕ) (ha : 1 ≤ a)
    (supply : ∀ u : Request (Fin a) L (Aux L (Fin a))
      (Tasks L (Fin a) J (Caps L W (Fin a) J)), Nonempty (Book u)) :
    ∃ (k N : ℕ) (x : ℕ → Fin N →
      Fin (dimension (card L) (card W) (card J) a) → ℤ), Sharp P k x := by
  classical
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  obtain ⟨l⟩ := ‹Nonempty L›
  obtain ⟨A,ia,x,motion,inj,eq⟩ := enumerate_family D good mv l (Fin a)
  let k := card (Label (Fin a))
  have hh : Family P k x := by
    refine ⟨motion,inj,fun n => ?_⟩
    rw [eq n]
    have hsize : 1 ≤ card (Fin a) := by simpa using ha
    refine ⟨reduced_spans (D n) l _ (QGrid.full (D n) (good n) hsize),
      reduced_hull (D n) l _,?_⟩
    exact (same_rows (Fintype.equivFin (Label (Fin a))).symm _).trans
      ((cut_iff (D n) l (Fin a) (Label (Fin a))).trans
        ((construct (D n) (good n) supply).trans (hn n)))
  have dim : card (Dim l W (Fin a) J) = dimension (card L) (card W) (card J) a := by
    rw [dim_formula,card_fin]
  let e := Fintype.equivFinOfCardEq dim
  have sharp : Sharp P k x := by
    refine ⟨hh,⟨a,by simp [k,QGrid.labels]⟩,?_,?_⟩
    · obtain ⟨i,hi⟩ := binary (W := W) (J := J) l (⟨0,ha⟩ : Fin a)
      exact ⟨i,fun n => by rw [eq n]; exact hi (D n)⟩
    · intro n
      have cost := (hh.2.2 n).2.2
      rw [eq n] at cost ⊢
      exact ⟨fun _ h => real_lower (D n) (good n) l h,
        ⟨fun h => (hn n).mp (real_decode (D n) (good n) l h),
          fun h => relax (cost.mpr h)⟩,upper (D n) (good n) l supply⟩
  exact ⟨k,card A,_,relabel_sharp (Fintype.equivFin A) e sharp⟩

theorem all_dimensions {L W J : Type} [Fintype L] [Fintype W] [Fintype J] [Nonempty L]
    (P : ℕ → Prop) (D : ℕ → Tests L W J) (good : ∀ n, Good (D n)) (mv : Moves D)
    (fixed : ∃ j, ∀ n, (D n).shift j = (D 0).shift j)
    (hn : ∀ n, Solvable (D n) ↔ P n) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ (k N : ℕ) (x : ℕ → Fin N → Fin d → ℤ),
      Sharp P k x := by
  classical
  have obtainN (r : Fin (4 * card L + 1)) := layouts L W (J ⊕ Fin r.val)
  choose start enough using obtainN
  let N := (∑ i, start i) + 1
  obtain ⟨d₀,h₀,hcover⟩ := progression (card L) (card W) (card J) N
  refine ⟨d₀,h₀,fun d hd => ?_⟩
  obtain ⟨a,r,ha,hr,hdim⟩ := hcover d hd
  let i : Fin (4 * card L + 1) := ⟨r,Nat.lt_succ_of_le hr⟩
  have hi : start i ≤ ∑ t, start t :=
    Finset.single_le_sum (f := start) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have ha' : start i ≤ a := by unfold N at ha; omega
  obtain ⟨E,em,eg,ee⟩ := duplicate D good mv fixed r
  have dim : d = dimension (card L) (card W) (card (J ⊕ Fin r)) a := by
    simpa only [card_sum,card_fin] using hdim
  rw [dim]
  apply from_tests P E eg em (fun n => (ee n).trans (hn n)) a (by unfold N at ha; omega)
  have hc := number_tasks L W (Fin a) (J ⊕ Fin r)
  rw [card_fin] at hc
  exact enough i a ha' _ hc.le

theorem universal_sharp (P : ℕ → Prop) (hP : REPred P) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ (k N : ℕ) (x : ℕ → Fin N → Fin d → ℤ),
      Sharp P k x := by
  obtain ⟨V,E,iv,ie,s,hs⟩ :=
    SwitchLogic.scheme_of_dioph P (Hilbert10.REPred.dioph_nat hP)
  obtain ⟨L,W,J,il,iw,ij,nl,D,mv,fx,hg,hm⟩ := compile_moves s
  exact all_dimensions P D hg mv fx (fun n => (hm n).trans (hs n))

theorem universal (P : ℕ → Prop) (hP : REPred P) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ (k N : ℕ) (x : ℕ → Fin N → Fin d → ℤ),
      Family P k x := by
  obtain ⟨d₀,h₀,h⟩ := universal_sharp P hP
  refine ⟨d₀,h₀,fun d hd => ?_⟩
  obtain ⟨k,N,x,hx⟩ := h d hd
  exact ⟨k,N,x,hx.1⟩

end Q21

