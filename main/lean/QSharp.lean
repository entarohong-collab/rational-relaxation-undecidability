import QRealWitness
import QPlusOne

/-! Both coefficient fields have the same two possible costs. A fixed
coordinate witnesses width one on the whole input family. -/
namespace Q21

variable {I I' A A' : Type} [Fintype I] [Fintype I']

def Sharp (P : ℕ → Prop) (k : ℕ) (x : ℕ → A → I → ℤ) : Prop :=
  Family P k x ∧ (∃ a : ℕ, k = 2 ^ (a+1)) ∧
    (∃ i, ∀ n, ∀ z ∈ Set.range (x n), z i = 0 ∨ z i = 1) ∧
    ∀ n, (∀ j, rAtMost (Set.range (x n)) j → k ≤ j) ∧
      (rAtMost (Set.range (x n)) k ↔ P n) ∧ atMost (Set.range (x n)) (k+1)

theorem relabel_sharp (g : A ≃ A') (e : I ≃ I') {P : ℕ → Prop} {k : ℕ}
    {x : ℕ → A → I → ℤ} (h : Sharp P k x) :
    Sharp P k (fun n i => coords e (x n (g.symm i))) := by
  obtain ⟨fam,power,⟨i,bin⟩,hs⟩ := h
  refine ⟨relabel g e fam,power,⟨e i,?_⟩,fun n => ?_⟩
  · rintro n _ ⟨j,rfl⟩
    simpa only [coords,Equiv.symm_apply_apply] using
      bin n (x n (g.symm j)) (Set.mem_range_self _)
  · obtain ⟨lo,mid,hi⟩ := hs n
    exact ⟨fun j h => lo j ((same_real g e _ _).mp h),
      (same_real g e _ _).trans mid,(same_cost g e _ _).mpr hi⟩

/-- Full dimension ensures that the width witness actually takes both values. -/
theorem binary_image {S : Set (I → ℤ)} (h : spans S) (i : I)
    (b : ∀ z ∈ S, z i = 0 ∨ z i = 1) :
    (fun z => z i) '' S = ({0,1} : Set ℤ) := by
  classical
  have nonconst (c : ℤ) : ∃ z ∈ S, z i ≠ c := by
    by_contra! nh
    let f : Form I := (-(c : ℚ),fun j => if j = i then 1 else 0)
    have ev (z : I → ℤ) : value f z = -(c : ℚ) + z i := by simp [value,f]
    have vanish := h f (by intro x hx; rw [ev,nh x hx]; simp) (fun _ => c+1)
    rw [ev] at vanish
    simp at vanish
  ext v
  simp only [Set.mem_image, Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact b z hz
  · rintro (rfl|rfl)
    · obtain ⟨z,hz,hne⟩ := nonconst 1
      exact ⟨z,hz,(b z hz).resolve_right hne⟩
    · obtain ⟨z,hz,hne⟩ := nonconst 0
      exact ⟨z,hz,(b z hz).resolve_left hne⟩

end Q21

namespace QGrid
open QChart QPacket

theorem binary {L W C J : Type} [DecidableEq L] [DecidableEq C] [DecidableEq J] [Fintype C]
    (l : L) (c : C) :
    ∃ i : Dim l W C J, ∀ D : Tests L W J, ∀ z ∈ Reduced D l C, z i = 0 ∨ z i = 1 := by
  refine ⟨.inl ⟨sel (sync J (l,c)),by simp [sel,sync]⟩,?_⟩
  rintro D _ ⟨z,t,⟨m,b,r,u,_,_,rfl,rfl⟩,rfl⟩
  simp only [dropAt,Sum.elim_inl,sel,point]
  split <;> simp

end QGrid
