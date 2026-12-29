import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Facets are defined only in terms of the real convex set. -/
namespace Q21.Polyhedron

variable {d k : ℕ}

abbrev Point (d : ℕ) := Fin d → ℝ

/-- A nonempty proper face, with the segment definition of a face. -/
def Proper (P F : Set (Point d)) : Prop :=
  F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ P F ∧ ¬ P ⊆ F

/-- The maximal nonempty proper faces, without reference to any inequality system. -/
def facets (P : Set (Point d)) : Set (Set (Point d)) :=
  {F | Proper P F ∧ ∀ G, Proper P G → F ⊆ G → G ⊆ F}

abbrev Form (d : ℕ) := Point d →ᵃ[ℝ] ℝ

variable (s : Fin k → Form d)

def region : Set (Point d) := {x | ∀ i, 0 ≤ s i x}

def active (i : Fin k) : Set (Point d) := {x | x ∈ region s ∧ s i x = 0}

def Essential : Prop :=
  ∀ i, ∃ u, s i u < 0 ∧ ∀ j, j ≠ i → 0 ≤ s j u

lemma mix (f : Form d) (x y : Point d) {a b : ℝ} (sum : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have val (w : Point d) : f w = f.linear w + f 0 := by
    simpa using f.map_vadd 0 w
  rw [val (a • x + b • y), map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, val x, val y]
  rw [show a = 1 - b by linarith]
  ring

lemma feasible : Convex ℝ (region s) := by
  intro x hx y hy a b ha hb hab i
  rw [mix _ x y hab]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Average one witness per strict constraint, keeping all previous strict slacks. -/
lemma simultaneous {F : Set (Point d)} (ne : F.Nonempty) (conv : Convex ℝ F)
    (sub : F ⊆ region s) (ex : ∀ i, ∃ x ∈ F, 0 < s i x) :
    ∃ x ∈ F, ∀ i, 0 < s i x := by
  suffices h : ∀ I : Finset (Fin k), ∃ x ∈ F, ∀ i ∈ I, 0 < s i x by
    simpa using h Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨x,hx,strict⟩ := ih
    obtain ⟨y,hy,good⟩ := ex i
    have pos : (0 : ℝ) < 1/2 := by norm_num
    have total : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    refine ⟨_,conv hx hy pos.le pos.le total,?_⟩
    intro j hj
    rw [mix _ x y total]
    rcases Finset.mem_insert.mp hj with rfl | hm
    · exact add_pos_of_nonneg_of_pos (mul_nonneg pos.le (sub hx _)) (mul_pos pos good)
    · exact add_pos_of_pos_of_nonneg (mul_pos pos (strict j hm)) (mul_nonneg pos.le (sub hy _))

lemma anchor (span : affineSpan ℝ (region s) = ⊤) (ess : Essential s) :
    ∃ x ∈ region s, ∀ i, 0 < s i x := by
  have ne : (region s).Nonempty := by
    rw [← affineSpan_nonempty (k := ℝ), span]
    exact ⟨0,AffineSubspace.mem_top ℝ _ _⟩
  apply simultaneous s ne (feasible s) (Set.Subset.refl _)
  intro i
  obtain ⟨u,hu,_⟩ := ess i
  by_contra! h
  have he : s i = AffineMap.const ℝ (Point d) (0 : ℝ) := by
    apply AffineMap.ext_on span
    exact fun x hx => (h x hx).antisymm (hx i)
  rw [he,AffineMap.const_apply] at hu
  exact lt_irrefl _ hu

end Q21.Polyhedron
