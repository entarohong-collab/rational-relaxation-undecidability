import QArith
import QAmbient

/-! Only the two pinning displacements move, along the same denominator coordinate. -/
namespace QPacket
open Encoding

variable {V E : Type}

private abbrev SignIndex (V E : Type) :=
  Bool ⊕ Labels (Query V E) (Bank V E) (V ⊕ Bool)

private def pinTest (b : Bool) : SignIndex V E :=
  .inr (.inr (.inl (.inr b)))

open scoped Classical in
private theorem pin_change (s : SwitchLogic.Scheme V E) (n : ℕ) (p : Bool) (w : Bank V E) :
    testVec s n (.inr p) w = testVec s 0 (.inr p) w +
      if w = base then (if p then (n : ℤ) else -(n : ℤ)) else 0 := by
  classical
  by_cases e : w = base
  · subst w
    cases p <;> simp [testVec,basis,lab,base]
    ring
  · cases p <;> simp [testVec,basis,e]

private theorem shifts (s : SwitchLogic.Scheme V E) :
    Moves (fun n => extend (raw (ratios s n))) := by
  classical
  refine ⟨pinTest false,pinTest true,some base,by simp [pinTest],?_⟩
  rintro n (c|u|(v|p)|⟨l,t,m,d⟩)
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro w
    simp [Q21.step,pinTest,extend]
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro w
    simp only [Q21.step,pinTest,Sum.inr.injEq,reduceCtorEq,↓reduceIte,ite_self,add_zero]
    rfl
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro w
    simp only [Q21.step,pinTest,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,↓reduceIte,ite_self,add_zero]
    rfl
  · refine ⟨rfl,rfl,rfl,?_⟩
    rintro (_|w)
    · simp only [reduceCtorEq,↓reduceIte,add_zero]
      rfl
    · change testVec s n (.inr p) w = testVec s 0 (.inr p) w + _
      cases p
      · simpa [pinTest,Q21.step] using pin_change s n false w
      · simpa [pinTest,Q21.step] using pin_change s n true w
  · cases m <;> cases d <;> refine ⟨rfl,rfl,rfl,?_⟩ <;> intro w <;>
      simp only [Q21.step,pinTest,Sum.inr.injEq,reduceCtorEq,↓reduceIte,ite_self,add_zero] <;> rfl

theorem compile_moves [Fintype V] [Fintype E] (s : SwitchLogic.Scheme V E) :
    ∃ (L W J : Type) (_ : Fintype L) (_ : Fintype W) (_ : Fintype J) (_ : Nonempty L)
      (D : ℕ → Tests L W J), Moves D ∧
      (∃ j, ∀ n, (D n).shift j = (D 0).shift j) ∧ (∀ n, Good (D n)) ∧
      ∀ n, Solvable (D n) ↔ s.Model n := by
  let : Nonempty (Slots (Query V E)) := ⟨(.inl s.pin,false)⟩
  let : Nonempty (Labels (Query V E) (Bank V E) (V ⊕ Bool)) := ⟨.inl none⟩
  refine ⟨Slots (Query V E), Option (Bank V E), SignIndex V E, inferInstance, inferInstance,
    inferInstance, inferInstance, fun n => extend (raw (ratios s n)), shifts s,
    ⟨.inl false, fun _ => rfl⟩, fun n => raw_good (ratios s n), ?_⟩
  intro n
  exact (extend_solves _).trans ((raw_solves _).trans (circuit s n))

end QPacket
