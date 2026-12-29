import QTwoPoints
import QThreshold
import QDemoExact

/-! Entry point for the article. For the matrix statement see Q21.journal.
Q21.fixed_family states the two exact minima and all height obstructions.
QDemo.exact_example concerns the separate, decidable numerical illustration. -/
namespace Q21

/-- Fix a single arithmetic scheme before choosing the dimension.
The bound here is sufficient and does not assert a least dimension. -/
theorem circuit_family :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (s : SwitchLogic.Scheme V E),
      CompleteRE s.Model ∧ ∀ d : ℕ,
        schemeLogThreshold (Fintype.card V) (Fintype.card E) ≤ d →
        ∃ (k N : ℕ) (x : ℕ → Table d N), Sharp s.Model k x := by
  obtain ⟨P,hP,bad,neg,red⟩ := SwitchLogic.complete_set_primrec
  obtain ⟨V,E,iv,ie,s,hs⟩ :=
    SwitchLogic.scheme_of_dioph P (Hilbert10.REPred.dioph_nat hP)
  have eq : s.Model = P := funext fun n => propext (hs n)
  refine ⟨V,E,iv,ie,s,?_,sharp_of_scheme_log s⟩
  rw [eq]
  exact ⟨hP,bad,neg,red⟩

end Q21
