import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Basic

/-! Data for a two-row problem. Signs are evaluated on physical displacements. -/
namespace QPacket

structure Vec (L W : Type) (K : Type) where
  a : L → K
  t : L → K
  w : W → K

structure Tests (L W J : Type) where
  kind : J → Bool
  shift : J → Vec L W ℤ

variable {L W J : Type}

def Window (n : ℕ) (a b : ℚ) : Prop :=
  0 < b ∧ (n : ℚ) * b < a ∧ a < ((n : ℚ) + 1) * b

def AffineFamily (D : ℕ → Tests L W J) : Prop :=
  ∀ n j, (D n).kind j = (D 0).kind j ∧
    (∀ l, ((D n).shift j).a l =
      ((D 0).shift j).a l + (n : ℤ) * (((D 1).shift j).a l - ((D 0).shift j).a l)) ∧
    (∀ l, ((D n).shift j).t l =
      ((D 0).shift j).t l + (n : ℤ) * (((D 1).shift j).t l - ((D 0).shift j).t l)) ∧
    (∀ w, ((D n).shift j).w w =
      ((D 0).shift j).w w + (n : ℤ) * (((D 1).shift j).w w - ((D 0).shift j).w w))

variable [Fintype L] [Fintype W]

def dot (f : Vec L W ℚ) (u : Vec L W ℤ) : ℚ :=
  (∑ i, f.a i * (u.a i : ℚ)) + (∑ i, f.t i * (u.t i : ℚ)) +
  ∑ i, f.w i * (u.w i : ℚ)

def Signs (D : Tests L W J) (f : Bool → Vec L W ℚ) : Prop :=
  ∀ j, 0 < dot (f (D.kind j)) (D.shift j)

def Good (D : Tests L W J) : Prop :=
  (∃ i j, D.kind i = false ∧ D.kind j = true ∧
    ∀ f, dot f (D.shift i) + dot f (D.shift j) = 0) ∧
  (∀ j, ∃ w, (D.shift j).w w = 1 ∨ (D.shift j).w w = -1) ∧
  (∀ f : W → ℚ, (∀ j, (∑ i, f i * ((D.shift j).w i : ℚ)) = 0) → ∀ i, f i = 0) ∧
  (∀ f, Signs D f → ∀ l, (f false).a l < 0 ∧ 0 < (f false).t l ∧
    0 < (f true).a l ∧ (f true).t l < 0)

def Works (D : Tests L W J) (f : Bool → Vec L W ℚ) : Prop :=
  Signs D f ∧ ∀ l, ∃ n : ℕ, Window n (-(f false).a l) ((f false).t l) ∧
    Window n ((f true).a l) (-(f true).t l)

def Solvable (D : Tests L W J) : Prop := ∃ f, Works D f

end QPacket

