import QArith
import Hilbert10.DPRM
import HaltingSet
import Represent

/-! The finite comparison scheme represents any fixed enumerable predicate. -/
namespace QPacket

theorem represent_re (P : ℕ → Prop) (h : REPred P) :
    ∃ (L W J : Type) (_ : Fintype L) (_ : Fintype W) (_ : Fintype J)
      (_ : Nonempty L) (D : ℕ → Tests L W J), AffineFamily D ∧
      (∀ n, Good (D n)) ∧ (∀ n, Solvable (D n) ↔ P n) := by
  obtain ⟨V,E,iv,ie,s,hs⟩ :=
    SwitchLogic.scheme_of_dioph P (Hilbert10.REPred.dioph_nat h)
  obtain ⟨L,W,J,il,iw,ij,nl,D,ha,hg,hm⟩ := compile_scheme s
  exact ⟨L,W,J,il,iw,ij,nl,D,ha,hg,fun n => (hm n).trans (hs n)⟩

end QPacket

