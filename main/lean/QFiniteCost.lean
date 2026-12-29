import QDomain
import QReindex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval

/-! Finite rational descriptions of finite lattice-convex inputs. -/
namespace Q21

variable {I : Type} [Fintype I] {S : Set (I → ℤ)}

/-- Strict signs at finitely many lattice points persist under rational approximation. -/
private theorem rational_point_cut (fin : S.Finite) (h : closedHull S)
    (z : I → ℤ) (hz : z ∉ S) :
    ∃ g : Form I, value g z < 0 ∧ ∀ x ∈ S, 0 < value g x := by
  classical
  have outside : lift z ∉ convexHull ℝ (lift '' S) := mt (lattice h z).mp hz
  obtain ⟨f,t,hz',hs⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((fin.image lift).isClosed_convexHull ℝ) outside
  let eval (x : I → ℤ) (a : ℝ × (I → ℝ)) := a.1 + ∑ i, a.2 i * (x i : ℝ)
  have cont (x : I → ℤ) : Continuous (eval x) := by
    unfold eval
    fun_prop
  let a : ℝ × (I → ℝ) := (-t, fun i => f (Pi.single i 1))
  have vals (x : I → ℤ) : eval x a = -t + f (lift x) := by
    have hx : lift x = ∑ i, (x i : ℝ) • (Pi.single i 1 : I → ℝ) := by
      funext j
      simp [lift,Finset.sum_apply,Pi.single_apply]
    rw [hx,map_sum]
    simp [eval,a,map_smul,mul_comm]
  let U := {c | eval z c < 0} ∩ ⋂ x ∈ S, {c | 0 < eval x c}
  have ho : IsOpen U :=
    (isOpen_lt (cont z) continuous_const).inter
      (fin.isOpen_biInter fun x _ => isOpen_lt continuous_const (cont x))
  have hn : a ∈ U := by
    refine ⟨show eval z a < 0 by rw [vals]; exact neg_add_neg_iff.mpr hz', ?_⟩
    apply Set.mem_iInter₂.mpr
    intro x hx
    change 0 < eval x a
    rw [vals, add_comm, ← sub_eq_add_neg]
    exact sub_pos.mpr (hs _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩))
  have dense : DenseRange (fun g : Form I => ((g.1 : ℝ), fun i => (g.2 i : ℝ))) :=
    DenseRange.prodMap Rat.denseRange_cast
      (DenseRange.piMap (f := fun _ : I => fun q : ℚ => (q : ℝ))
        (fun _ => Rat.denseRange_cast))
  obtain ⟨g,hg⟩ := dense.exists_mem_open ho ⟨a,hn⟩
  have eq (x : I → ℤ) : (value g x : ℝ) =
      eval x ((g.1 : ℝ), fun i => (g.2 i : ℝ)) := by
    simp [value,eval]
  refine ⟨g, ?_, ?_⟩
  · have u := (eq z).trans_lt hg.1
    exact_mod_cast u
  · intro x hx
    have u : 0 < (value g x : ℝ) := by
      rw [eq]
      exact Set.mem_iInter₂.mp hg.2 x hx
    exact_mod_cast u

/-- Two bounds per coordinate and one cut per omitted point of the box suffice. -/
theorem cost_in_box (fin : S.Finite) (h : closedHull S) (a b : I → ℤ)
    (box : S ⊆ Set.Icc a b) :
    atMost S (2 * Fintype.card I + (Set.Icc a b \ S).ncard) := by
  classical
  let T := Set.Icc a b \ S
  have ft : T.Finite := (Set.finite_Icc a b).subset fun _ hx => hx.1
  let _ : Fintype T := ft.fintype
  choose g lose keep using fun z : T => rational_point_cut fin h z.val z.property.2
  let lo (i : I) : Form I := (-(a i : ℚ), Pi.single i 1)
  let hi (i : I) : Form I := ((b i : ℚ), Pi.single i (-1))
  have hlo (x : I → ℤ) (i : I) : 0 ≤ value (lo i) x ↔ a i ≤ x i := by
    simp [value,lo,Pi.single_apply]
  have hhi (x : I → ℤ) (i : I) : 0 ≤ value (hi i) x ↔ x i ≤ b i := by
    simp [value,hi,Pi.single_apply,← sub_eq_add_neg]
  let F : (I ⊕ I) ⊕ T → Form I := Sum.elim (Sum.elim lo hi) g
  have cut : cuts S F := by
    intro x
    constructor
    · intro ok
      have mem : x ∈ Set.Icc a b :=
        ⟨fun i => (hlo x i).mp (ok (.inl (.inl i))),
         fun i => (hhi x i).mp (ok (.inl (.inr i)))⟩
      by_contra hx
      let z : T := ⟨x,mem,hx⟩
      exact (lose z).not_ge (ok (.inr z))
    · intro hx j
      rcases j with (i|i)|z
      · exact (hlo x i).mpr ((box hx).1 i)
      · exact (hhi x i).mpr ((box hx).2 i)
      · exact (keep z x hx).le
  have size : Fintype.card ((I ⊕ I) ⊕ T) = 2 * Fintype.card I + (Set.Icc a b \ S).ncard := by
    rw [Fintype.card_sum,Fintype.card_sum,two_mul,Set.fintypeCard_eq_ncard]
  rw [← size]
  exact (same_rows (Fintype.equivFin _) S).mp ⟨F,cut⟩

theorem finite_cost (fin : S.Finite) (h : closedHull S) : ∃ k, atMost S k := by
  by_cases he : S = ∅
  · subst S
    refine ⟨1,fun _ => (-1,0),fun x => ?_⟩
    simp [value]
  obtain ⟨a,ha⟩ := fin.bddBelow
  obtain ⟨b,hb⟩ := fin.bddAbove
  exact ⟨_,cost_in_box fin h a b (fun _ hx => ⟨ha hx,hb hx⟩)⟩

end Q21
