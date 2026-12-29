import QAmbient
import Mathlib.Data.Fintype.BigOperators

/-! Relabeling the inputs, the coordinates and the inequalities by finite ordinals. -/
namespace Q21

variable {I I' K K' A A' : Type}

def atMost [Fintype I] (S : Set (I → ℤ)) (k : ℕ) : Prop :=
  ∃ f : Fin k → Form I, cuts S f

def Family [Fintype I] (P : ℕ → Prop) (k : ℕ) (x : ℕ → A → I → ℤ) : Prop :=
  Opposite x ∧ (∀ n, Function.Injective (x n)) ∧
    ∀ n, spans (Set.range (x n)) ∧ closedHull (Set.range (x n)) ∧
      (atMost (Set.range (x n)) k ↔ P n)

def coords (e : I ≃ I') (x : I → ℤ) : I' → ℤ := fun j => x (e.symm j)

theorem coords_inv (e : I ≃ I') (x : I → ℤ) : coords e.symm (coords e x) = x := by
  funext i
  simp [coords]

@[simp] theorem coords_rev (e : I ≃ I') (x : I' → ℤ) : coords e (coords e.symm x) = x := by
  funext i
  simp [coords]

theorem coords_mem (g : A ≃ A') (e : I ≃ I') (x : A → I → ℤ) (z : I → ℤ) :
    coords e z ∈ Set.range (fun i => coords e (x (g.symm i))) ↔ z ∈ Set.range x := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨g.symm i, by simpa only [coords_inv] using congrArg (coords e.symm) hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨g i,by simp⟩

theorem same_hull (g : A ≃ A') (e : I ≃ I') (x : A → I → ℤ)
    (hx : closedHull (Set.range x)) :
    closedHull (Set.range (fun i => coords e (x (g.symm i)))) := by
  intro B _ f hf p hp hs a avg
  have mem (i) : coords e.symm (f i) ∈ Set.range x := by
    apply (coords_mem g e x _).mp
    simpa only [coords_rev] using hf i
  have u := hx B (fun i => coords e.symm (f i)) mem p hp hs (coords e.symm a)
    (fun o => avg (e o))
  simpa only [coords_rev] using (coords_mem g e x _).mpr u

theorem opposite_reindex (g : A ≃ A') (e : I ≃ I') (x : ℕ → A → I → ℤ)
    (hx : Opposite x) : Opposite (fun n i => coords e (x n (g.symm i))) := by
  classical
  obtain ⟨a,b,o,hab,h⟩ := hx
  refine ⟨g a,g b,e o,g.injective.ne hab,?_⟩
  intro n i j
  simpa [coords,step,Equiv.symm_apply_eq] using h n (g.symm i) (e.symm j)

variable [Fintype I] [Fintype I']

def pull (e : I ≃ I') (f : Form I') : Form I := (f.1,fun i => f.2 (e i))

theorem pull_value (e : I ≃ I') (f : Form I') (z : I → ℤ) :
    value (pull e f) z = value f (coords e z) := by
  apply congrArg (f.1 + ·)
  apply Fintype.sum_equiv e
  intro i
  simp [pull,coords]

theorem push_value (e : I ≃ I') (f : Form I) (z : I → ℤ) :
    value (pull e.symm f) (coords e z) = value f z := by
  rw [pull_value,coords_inv]

theorem same_span (g : A ≃ A') (e : I ≃ I') (x : A → I → ℤ)
    (hx : spans (Set.range x)) : spans (Set.range (fun i => coords e (x (g.symm i)))) := by
  intro f hf z
  have u := hx (pull e f) (fun y hy => by rw [pull_value]; exact hf _ ((coords_mem g e x y).mpr hy))
    (coords e.symm z)
  rw [pull_value] at u
  simpa only [coords_rev] using u

theorem same_cost (g : A ≃ A') (e : I ≃ I') (x : A → I → ℤ) (k : ℕ) :
    atMost (Set.range (fun i => coords e (x (g.symm i)))) k ↔ atMost (Set.range x) k := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun i => pull e (f i),fun z => ?_⟩
    simp only [pull_value,hf (coords e z),coords_mem]
  · rintro ⟨f,hf⟩
    refine ⟨fun i => pull e.symm (f i),fun z => ?_⟩
    have h := (hf (coords e.symm z)).trans (coords_mem g e x _).symm
    simpa only [pull_value,coords_rev] using h

theorem same_rows (e : K ≃ K') (S : Set (I → ℤ)) :
    (∃ f : K → Form I, cuts S f) ↔ ∃ f : K' → Form I, cuts S f := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun i => f (e.symm i),fun z => e.symm.forall_congr_right.trans (h z)⟩
  · rintro ⟨f,h⟩
    exact ⟨fun i => f (e i),fun z => e.forall_congr_right.trans (h z)⟩

theorem relabel (g : A ≃ A') (e : I ≃ I') {P : ℕ → Prop} {k : ℕ}
    {x : ℕ → A → I → ℤ} (h : Family P k x) :
    Family P k (fun n i => coords e (x n (g.symm i))) := by
  refine ⟨opposite_reindex g e x h.1,?_,?_⟩
  · intro n i j eq
    apply g.symm.injective
    apply h.2.1 n
    simpa only [coords_inv] using congrArg (coords e.symm) eq
  · intro n
    obtain ⟨hs,hc,hm⟩ := h.2.2 n
    exact ⟨same_span g e _ hs,same_hull g e _ hc,(same_cost g e _ _).trans hm⟩

end Q21

