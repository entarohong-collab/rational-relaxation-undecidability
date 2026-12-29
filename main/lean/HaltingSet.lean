import Mathlib.Computability.Halting

/-! The halting problem at input zero, indexed by natural numbers. -/

namespace SwitchLogic

open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)

/-- A single enumerable predicate on the naturals with nonenumerable complement. -/
theorem hard_set :
    ∃ P : ℕ → Prop, REPred P ∧ ¬ ComputablePred P ∧ ¬ REPred (fun n => ¬ P n) := by
  let P : ℕ → Prop := fun n => (eval (Denumerable.ofNat Code n) 0).Dom
  have pos : REPred P :=
    Partrec.comp (ComputablePred.halting_problem_re 0) (Primrec.ofNat Code).to_comp
  have neg : ¬ REPred (fun n => ¬ P n) := by
    intro h
    have pull : REPred (fun c : Code => ¬ P (Encodable.encode c)) :=
      Partrec.comp h Primrec.encode.to_comp
    apply ComputablePred.halting_problem_not_re 0
    simpa [P] using pull
  exact ⟨P, pos, fun h => neg h.not.to_re, neg⟩

end SwitchLogic
