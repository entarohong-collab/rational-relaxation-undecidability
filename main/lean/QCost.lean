import QReindex
import HaltingSet

/-! Number of rational affine inequalities. Inclusion of tautologies makes
"at most" equivalent to the existence of a table with this many rows. -/
namespace Q21

variable {I : Type} [Fintype I] {S : Set (I → ℤ)}

theorem pad {j k : ℕ} (h : atMost S j) (jk : j ≤ k) : atMost S k := by
  obtain ⟨f,hf⟩ := h
  let F (i : Fin k) : Form I := if h : i.val < j then f ⟨i.val,h⟩ else (0,0)
  refine ⟨F,fun x => ?_⟩
  rw [← hf x]
  constructor
  · intro hx i
    simpa [F] using hx ⟨i.val,lt_of_lt_of_le i.isLt jk⟩
  · intro hx i
    unfold F
    split
    · exact hx _
    · simp [value]

def isRC (S : Set (I → ℤ)) (r : ℕ) : Prop :=
  atMost S r ∧ ∀ t : ℕ, atMost S t → r ≤ t

theorem isRC.iff {r : ℕ} (h : isRC S r) (k : ℕ) :
    r ≤ k ↔ atMost S k := ⟨pad h.1,h.2 k⟩

theorem isRC.unique {r s : ℕ} (h : isRC S r) (g : isRC S s) : r = s :=
  le_antisymm (h.2 _ g.1) (g.2 _ h.1)

abbrev Table (d N : ℕ) := Fin N → Fin d → ℤ

theorem no_program {d N k : ℕ} {x : ℕ → Table d N} (input : Primrec x)
    (hard : ¬ComputablePred (fun n => atMost (Set.range (x n)) k)) :
    ¬ ∃ A : Table d N →. ℕ, Partrec A ∧
      ∀ n, ∃ r ∈ A (x n), isRC (Set.range (x n)) r := by
  rintro ⟨A,alg,correct⟩
  choose f hf using correct
  have comp : Computable f := (alg.comp input.to_comp).of_eq_tot (fun n => (hf n).1)
  have le : ComputablePred (fun n => f n ≤ k) :=
    ⟨inferInstance, Primrec.nat_le.decide.to_comp.comp comp (Computable.const k)⟩
  exact hard (le.of_eq fun n => (hf n).2.iff k)

end Q21

