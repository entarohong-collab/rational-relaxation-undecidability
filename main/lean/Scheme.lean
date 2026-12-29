import Arithmetic

/-! Positive natural-valued circuits with one distinguished input. -/
namespace SwitchLogic

structure Scheme (V E : Type) where
  pin : V
  left : E → V
  right : E → V
  out : E → V
  mul : E → Bool

variable {V E : Type}

def Scheme.Model (s : Scheme V E) (n : ℕ) : Prop :=
  ∃ x : V → ℕ, (∀ i, 0 < x i) ∧ x s.pin = n + 1 ∧
    ∀ e, x (s.out e) = «calc» (s.mul e) (x (s.left e)) (x (s.right e))

end SwitchLogic
