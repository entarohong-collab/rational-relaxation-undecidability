import HaltingSet

/-! A single halting predicate with primitive recursive many-one reductions. -/

namespace SwitchLogic

open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)

/-- The zero-input halting set works for every source predicate.
Only the program, never the target predicate, depends on the source. -/
theorem complete_set_primrec :
    ∃ P : ℕ → Prop, REPred P ∧ (¬ ComputablePred P) ∧
      (¬ REPred (fun n => ¬ P n)) ∧
      ∀ Q : ℕ → Prop, REPred Q → ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, P (f n) ↔ Q n := by
  let P : ℕ → Prop := fun n => (eval (Denumerable.ofNat Code n) 0).Dom
  have pos : REPred P :=
    Partrec.comp (ComputablePred.halting_problem_re 0) (Primrec.ofNat Code).to_comp
  have neg : ¬ REPred (fun n => ¬ P n) := by
    intro h
    have pull : REPred (fun c : Code => ¬ P (Encodable.encode c)) :=
      Partrec.comp h Primrec.encode.to_comp
    apply ComputablePred.halting_problem_not_re 0
    simpa [P] using pull
  refine ⟨P, pos, fun h => neg h.not.to_re, neg, ?_⟩
  intro Q hQ
  let g : ℕ →. ℕ := fun n =>
    (Part.assert (Q n) fun _ => Part.some ()).map fun _ => (0 : ℕ)
  have hg : Partrec g := hQ.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg)
  have build : Primrec (fun n : ℕ => Code.comp c (Code.const n)) :=
    Code.primrec₂_comp.comp (Primrec.const c) Code.primrec_const
  refine ⟨fun n => Encodable.encode (Code.comp c (Code.const n)), Primrec.encode.comp build, ?_⟩
  intro n
  simp only [P, Denumerable.ofNat_encode]
  rw [Code.eval]
  simp [Code.eval_const, hc, g, Part.assert]

/-- The same assertion with computable many-one reductions. -/
theorem complete_set :
    ∃ P : ℕ → Prop, REPred P ∧ (¬ ComputablePred P) ∧
      (¬ REPred (fun n => ¬ P n)) ∧
      ∀ Q : ℕ → Prop, REPred Q → ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, P (f n) ↔ Q n := by
  obtain ⟨P, pos, bad, neg, hard⟩ := complete_set_primrec
  refine ⟨P, pos, bad, neg, ?_⟩
  intro Q hQ
  obtain ⟨f, hf, eq⟩ := hard Q hQ
  exact ⟨f, hf.to_comp, eq⟩

end SwitchLogic
