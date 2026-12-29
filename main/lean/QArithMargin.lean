import QArithWindows
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A common positive margin supplies opposite anchors and a primitive coordinate. -/
namespace QPacket.Encoding

variable {L W J : Type}

def extend (D : Tests L W J) : Tests L (Option W) (Bool ⊕ J) where
  kind := Sum.elim id D.kind
  shift := Sum.elim
    (fun c => ⟨0,0,fun i => match i with
      | none => if c then 1 else -1
      | some _ => 0⟩)
    (fun j => ⟨(D.shift j).a, (D.shift j).t, fun i => match i with
      | none => if D.kind j then -1 else 1
      | some u => (D.shift j).w u⟩)

theorem extend_affine (D : ℕ → Tests L W J) (h : AffineFamily D) :
    AffineFamily (fun n => extend (D n)) := by
  intro n j
  cases j with
  | inl c => simp [extend]
  | inr j =>
    have eq := (h n j).1
    refine ⟨eq, (h n j).2.1, (h n j).2.2.1, ?_⟩
    intro w
    cases w with
    | none => simp [extend,eq,(h 1 j).1]
    | some w => exact (h n j).2.2.2 w

def restrict (f : Vec L (Option W) ℚ) : Vec L W ℚ :=
  ⟨f.a,f.t,fun w => f.w (some w)⟩

variable [Fintype L] [Fintype W]

private theorem anchor (D : Tests L W J) (f : Vec L (Option W) ℚ) (c : Bool) :
    dot f ((extend D).shift (.inl c)) = if c then f.w none else -f.w none := by
  cases c <;> simp [dot,extend,Fintype.sum_option]

private theorem pay (D : Tests L W J) (f : Vec L (Option W) ℚ) (j : J) :
    dot f ((extend D).shift (.inr j)) =
    dot (restrict f) (D.shift j) - (if D.kind j then f.w none else -f.w none) := by
  cases eq : D.kind j <;> simp [dot,extend,Fintype.sum_option,eq,restrict] <;> ring

theorem restrict_signs (D : Tests L W J) (f : Bool → Vec L (Option W) ℚ)
    (h : Signs (extend D) f) : Signs D (fun c => restrict (f c)) := by
  intro j
  have hp := h (.inr j)
  have hp' := h (.inl (D.kind j))
  change 0 < dot (f (D.kind j)) _ at hp hp'
  rw [anchor] at hp'
  rw [pay] at hp
  exact hp'.trans (sub_pos.mp hp)

theorem extend_good (D : Tests L W J)
    (span : ∀ f : W → ℚ, (∀ j, (∑ i, f i * ((D.shift j).w i : ℚ)) = 0) → ∀ i, f i = 0)
    (pos : ∀ f, Signs D f → ∀ l, (f false).a l < 0 ∧ 0 < (f false).t l ∧
       0 < (f true).a l ∧ (f true).t l < 0) : Good (extend D) := by
  refine ⟨⟨.inl false,.inl true,rfl,rfl,?_⟩,?_,?_, fun f h => pos _ (restrict_signs D f h)⟩
  · intro f
    simp [anchor]
  · intro j
    refine ⟨none,?_⟩
    cases j with
    | inl b => cases b <;> simp [extend]
    | inr j => cases eq : D.kind j <;> simp [extend,eq]
  · intro f h i
    have a := h (.inl true)
    simp [Fintype.sum_option, extend] at a
    cases i with
    | none => exact a
    | some i =>
      refine span (fun v => f (some v)) ?_ i
      intro j
      have b := h (.inr j)
      simpa [Fintype.sum_option,extend,a] using b

theorem extend_solves [Fintype J] [Nonempty J] (D : Tests L W J) :
    Solvable (extend D) ↔ Solvable D := by
  constructor
  · rintro ⟨f,h,w⟩
    exact ⟨fun c => restrict (f c),restrict_signs D f h,w⟩
  · rintro ⟨f,h,w⟩
    let val := fun j => dot (f (D.kind j)) (D.shift j)
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ val Finset.univ_nonempty
    let ε := val j / 2
    have ep := half_pos (show 0 < val j from h j)
    let g : Bool → Vec L (Option W) ℚ := fun b =>
      ⟨(f b).a,(f b).t,fun i => match i with
        | none => if b then ε else -ε
        | some i => (f b).w i⟩
    refine ⟨g,?_,w⟩
    rintro (b|i)
    · rw [anchor]
      cases b <;> simpa [extend,g,ε] using ep
    · rw [pay]
      have he : ε < val i := (half_lt_self (show 0 < val j from h j)).trans_le
        (hj i (Finset.mem_univ i))
      have eq : (if D.kind i then (g (D.kind i)).w none else -(g (D.kind i)).w none) = ε := by
        cases D.kind i <;> simp [g]
      exact sub_pos.mpr (eq.trans_lt he)

end QPacket.Encoding
