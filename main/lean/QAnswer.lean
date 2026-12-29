import QRepresent
import QPrimitive
import QCost
import QDomain

/-! A fixed number of points, given by a primitive recursive table of integers.
No promise on the behavior of an alleged algorithm on invalid inputs is made. -/
namespace Q21

def admissible {d N : ℕ} (x : Table d N) : Prop :=
  Function.Injective x ∧ (Set.range x).Finite ∧
  affineSpan ℝ (lift '' Set.range x) = ⊤ ∧
  ∀ z, lift z ∈ convexHull ℝ (lift '' Set.range x) ↔ z ∈ Set.range x

def algorithm (d N : ℕ) : Prop :=
  ∃ A : Table d N →. ℕ, Partrec A ∧
    ∀ x, admissible x → ∃ r ∈ A x, isRC (Set.range x) r

theorem family_inputs {d N k : ℕ} {x : ℕ → Table d N} {P : ℕ → Prop}
    (h : Family P k x) :
    Primrec x ∧ Opposite x ∧ (∀ n, admissible (x n)) ∧
      (fun n => atMost (Set.range (x n)) k) = P := by
  refine ⟨list_primitive h.1,h.1,fun n => ?_,funext fun n => propext (h.2.2 n).2.2⟩
  exact ⟨h.2.1 n,Set.finite_range _,full_span (h.2.2 n).1,lattice (h.2.2 n).2.1⟩

/-- A fixed threshold on a fixed length table in every sufficiently large dimension.
The negative instances on the displayed family are not even enumerable. -/
theorem undecidable :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (k N : ℕ) (x : ℕ → Table d N), Primrec x ∧ Opposite x ∧
      (∀ n, admissible (x n)) ∧
      REPred (fun n => atMost (Set.range (x n)) k) ∧
      (¬ ComputablePred (fun n => atMost (Set.range (x n)) k)) ∧
      (¬ REPred (fun n => ¬ atMost (Set.range (x n)) k)) ∧
      ¬ algorithm d N := by
  obtain ⟨P,hP,hc,hn⟩ := SwitchLogic.hard_set
  obtain ⟨d₀,a,h⟩ := universal P hP
  refine ⟨d₀,a,fun d hd => ?_⟩
  obtain ⟨k,N,x,hx⟩ := h d hd
  obtain ⟨pr,mv,valid,eq⟩ := family_inputs hx
  have bad : ¬ComputablePred (fun n => atMost (Set.range (x n)) k) := eq.symm ▸ hc
  refine ⟨k,N,x,pr,mv,valid,eq.symm ▸ hP,bad,?_,?_⟩
  · intro yes
    exact hn (yes.of_eq fun n => not_congr (hx.2.2 n).2.2)
  · rintro ⟨A,ha,exactness⟩
    exact no_program pr bad ⟨A,ha,fun n => exactness (x n) (valid n)⟩

/-- Negative answer to the universal question about rational relaxation complexity. -/
theorem question21 : ¬ (∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, algorithm d N) := by
  obtain ⟨d₀,h,all⟩ := undecidable
  obtain ⟨_,N,_,_,_,_,_,_,_,bad⟩ := all d₀ le_rfl
  exact fun claim => bad (claim d₀ h N)

end Q21

