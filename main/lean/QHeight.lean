import QHeightBox

/-! A computable height bound for affirmative instances would enumerate
the negative ones by simultaneous finite counterexamples. -/
namespace Q21

variable {d N k : ℕ}

/-- In every row, the coordinate indexed by none is the affine constant. -/
abbrev IntegralRows (d k : ℕ) := Fin k × Option (Fin d) → ℤ

def integralValue (F : IntegralRows d k) (i : Fin k) (z : Fin d → ℤ) : ℤ :=
  F (i,none) + ∑ j, F (i,some j) * z j

def exactIntegral (X : Set (Fin d → ℤ)) (F : IntegralRows d k) : Prop :=
  ∀ z, (∀ i, 0 ≤ integralValue F i z) ↔ z ∈ X

def withinHeight (B : ℕ) (F : IntegralRows d k) : Prop :=
  ∀ ix, |F ix| ≤ (B : ℤ)

theorem exactIntegral.atMost {X : Set (Fin d → ℤ)} {F : IntegralRows d k}
    (h : exactIntegral X F) : Q21.atMost X k := by
  refine ⟨fun i => ((F (i,none) : ℚ), fun j => (F (i,some j) : ℚ)),fun z => ?_⟩
  rw [← h z]
  apply forall_congr'
  intro i
  have e : value ((F (i,none) : ℚ), fun j => (F (i,some j) : ℚ)) z =
      (integralValue F i z : ℚ) := by
    simp [value,integralValue]
  rw [e]
  simp

namespace Height

/-- Each table in the coefficient box has some error in the point box. -/
def badWindow (x : Table d N) (k B R : ℕ) : Prop :=
  ∀ F : IntegralRows d k, withinHeight B F →
    ¬ ∀ z : Fin d → ℤ, (∀ j, |z j| ≤ (R : ℤ)) →
      ((∀ i, 0 ≤ integralValue F i z) ↔ z ∈ Set.range x)

/-- Taking the maximum over the finite coefficient box does not require
a common erroneous point or an effective bound for the radius. -/
theorem window_iff (x : Table d N) (k B : ℕ) :
    (∃ R, badWindow x k B R) ↔
      ¬ ∃ F : IntegralRows d k, withinHeight B F ∧ exactIntegral (Set.range x) F := by
  classical
  constructor
  · rintro ⟨_,h⟩ ⟨F,hB,hF⟩
    exact h F hB (fun z _ => hF z)
  · intro hn
    let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
    let T := Fin k × Option (Fin d) → ↥I
    have fails (g : T) : ∃ z : Fin d → ℤ,
        ¬ ((∀ i, 0 ≤ integralValue (fun ix => (g ix).val) i z) ↔ z ∈ Set.range x) := by
      apply not_forall.mp
      intro h
      exact hn ⟨fun ix => (g ix).val,fun ix => abs_le.mpr
        (Finset.mem_Icc.mp (g ix).property),h⟩
    choose z hz using fails
    let r (g : T) := Finset.univ.sup fun j => (z g j).natAbs
    refine ⟨Finset.univ.sup r,fun F hB hF => ?_⟩
    let g : T := fun ix => ⟨F ix, Finset.mem_Icc.mpr (abs_le.mp (hB ix))⟩
    apply hz g
    apply hF (z g)
    intro j
    have h1 : (z g j).natAbs ≤ r g :=
      Finset.le_sup (f := fun j => (z g j).natAbs) (Finset.mem_univ j)
    have h2 : r g ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ g)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h1.trans h2

private theorem window_prim {x : ℕ → Table d N} (input : Primrec x) (k : ℕ) :
    PrimrecPred (fun u : (ℕ × ℕ) × ℕ => badWindow (x u.1.1) k u.1.2 u.2) := by
  classical
  unfold badWindow withinHeight
  apply all_box (Primrec.snd.comp Primrec.fst)
  intro β _ f F hf hF
  apply PrimrecPred.not
  apply all_box (Primrec.snd.comp hf)
  intro γ _ g z hg hz
  have pt : Primrec (fun u => x (f (g u)).1.1) :=
    input.comp (Primrec.fst.comp (Primrec.fst.comp (hf.comp hg)))
  have member : PrimrecPred (fun u => z u ∈ Set.range (x (f (g u)).1.1)) := by
    have same (i : Fin N) : PrimrecPred fun u => x (f (g u)).1.1 i = z u := by
      have h := all_fin (fun u j => x (f (g u)).1.1 i j = z u j) (fun j =>
        Primrec.eq.comp (Primrec.fin_app.comp
          (Primrec.fin_app.comp pt (Primrec.const i)) (Primrec.const j)) (hz j))
      exact h.of_eq fun _ => funext_iff.symm
    have absent := all_fin (fun u i => x (f (g u)).1.1 i ≠ z u) (fun i => (same i).not)
    exact absent.not.of_eq (by intro u; simp [Set.mem_range])
  have pass : PrimrecPred (fun u => ∀ i, 0 ≤ integralValue (F (g u)) i (z u)) := by
    apply all_fin
    intro i
    apply Primrec.int_nonneg.comp
    exact add_int.comp ((hF (i,none)).comp hg)
      (sum_int (fun u j => F (g u) (i,some j) * z u j)
        (fun j => Primrec.int_mul.comp ((hF (i,some j)).comp hg) (hz j)))
  exact ((pass.and member).or (pass.not.and member.not)).of_eq (by intro u; tauto)

theorem failure_re {x : ℕ → Table d N} (input : Primrec x) (k : ℕ) {B : ℕ → ℕ}
    (hB : Computable B) :
    REPred (fun n => ¬ ∃ F : IntegralRows d k,
      withinHeight (B n) F ∧ exactIntegral (Set.range (x n)) F) := by
  have re := Hilbert10.ComputablePred.rePred_exists (window_prim input k).computablePred
  exact (Hilbert10.REPred.comp_computable re (Computable.id.pair hB)).of_eq
    (fun n => window_iff (x n) k (B n))

end Height

/-- A bound for one exact representative per affirmative input already suffices
to contradict nonenumerability of the complement. -/
theorem unbounded_height {d N k : ℕ} {x : ℕ → Table d N} (input : Primrec x)
    (neg : ¬ REPred (fun n => ¬ atMost (Set.range (x n)) k)) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, atMost (Set.range (x n)) k →
      ∃ F : IntegralRows d k, withinHeight (B n) F ∧ exactIntegral (Set.range (x n)) F := by
  rintro ⟨B,hB,bound⟩
  apply neg
  apply (Height.failure_re input k hB).of_eq
  intro n
  exact not_congr ⟨fun ⟨_,_,h⟩ => h.atMost, bound n⟩

end Q21
