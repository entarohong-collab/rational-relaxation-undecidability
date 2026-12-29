import QGrid
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sets

/-! Delete one selector. The ambient variables are now independent integers. -/
namespace Q21

abbrev Form (I : Type) := ℚ × (I → ℚ)

def value {I : Type} [Fintype I] (f : Form I) (x : I → ℤ) : ℚ :=
  f.1 + ∑ i, f.2 i * (x i : ℚ)

def cuts {I K : Type} [Fintype I] (S : Set (I → ℤ)) (f : K → Form I) : Prop :=
  ∀ x, (∀ i, 0 ≤ value (f i) x) ↔ x ∈ S

def spans {I : Type} [Fintype I] (S : Set (I → ℤ)) : Prop :=
  ∀ f, (∀ x ∈ S, value f x = 0) → ∀ x, value f x = 0

def closedHull {I : Type} (S : Set (I → ℤ)) : Prop :=
  ∀ (A : Type) [Fintype A] (x : A → I → ℤ), (∀ i, x i ∈ S) →
  ∀ p : A → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
  ∀ a : I → ℤ, (∀ o, (a o : ℝ) = ∑ i, p i * (x i o : ℝ)) → a ∈ S

def step {T : Type} [DecidableEq T] (a b : T) (n : ℕ) (i : T) : ℤ :=
  if i = a then -(n : ℤ) else if i = b then n else 0

def Opposite {A I : Type} (x : ℕ → A → I → ℤ) : Prop := by
  classical
  exact ∃ (a b : A) (o : I), a ≠ b ∧ ∀ n i j,
    x n i j = x 0 i j + if j = o then step a b n i else 0

end Q21

namespace QPacket

def Moves {L W J : Type} (D : ℕ → Tests L W J) : Prop := by
  classical
  exact ∃ (a b : J) (o : W), a ≠ b ∧ ∀ n j,
    (D n).kind j = (D 0).kind j ∧
    ((D n).shift j).a = ((D 0).shift j).a ∧
    ((D n).shift j).t = ((D 0).shift j).t ∧
    ∀ w, ((D n).shift j).w w = ((D 0).shift j).w w +
      if w = o then Q21.step a b n j else 0

end QPacket

namespace QGrid
open QChart QPacket

variable {L W C J : Type}

abbrev Dim (l : L) (W C J : Type) :=
  {o : Ix L W C J // o ≠ sel (.inl l)} ⊕ L

def dropAt (l : L) (z : Ground L W C J) (t : L → ℤ) : Dim l W C J → ℤ :=
  Sum.elim (fun o => z o.val) t

def Reduced [DecidableEq L] [DecidableEq J]
    (D : Tests L W J) (l : L) (C : Type) [Fintype C] [DecidableEq C] :
    Set (Dim l W C J → ℤ) :=
  {x | ∃ z t, X D z t ∧ x = dropAt l z t}

end QGrid

