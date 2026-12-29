import QCube
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Group.Pi.Lemmas

/-! Local charts for the fixed-dimensional integer input. Each chart keeps all time axes. -/
namespace QChart
open QPacket QCube

abbrev Aux (L C : Type) := (L × C) ⊕ Bool
abbrev Mode (L C J : Type) := L ⊕ ((L × C) ⊕ J)

variable {L W C J : Type}

abbrev gate (C J : Type) (l : L) : Mode L C J := .inl l
abbrev sync (J : Type) (h : L × C) : Mode L C J := .inr (.inl h)
abbrev cal (L C : Type) (j : J) : Mode L C J := .inr (.inr j)

def auxType (D : Tests L W J) : ((L × C) ⊕ J) → Aux L C :=
  Sum.elim Sum.inl (fun j => Sum.inr (D.kind j))

/-- r marks the possible second position over an exceptional odd vertex. -/
def Chart (m : Mode L C J) (b : Cube C) (r : Bool) : Prop :=
  r = false ∨ match m with
    | .inl _ => False
    | .inr (.inl _) => b = peak false ∨ b = peak true
    | .inr (.inr _) => b = peak true

def Thick [DecidableEq L] (m : Mode L C J) (b : Cube C) (t : L → ℤ) : Prop :=
  match m with
  | .inl l => ¬zeroTail b ∧ ∃ z : ℤ, |z| ≤ 2 ∧ t = Pi.single l z
  | .inr _ => False

def Listed [Fintype C] [DecidableEq L]
    (m : Mode L C J) (b : Cube C) (r : Bool) (t : L → ℤ) : Prop :=
  (r = false ∧ weight b % 2 = 0 ∧ (t = 0 ∨ Thick m b t)) ∨ (r = true ∧ t = 0)

/-- A rational row described by the slopes in each cube. -/
structure Row (L W C J : Type) where
  base : Mode L C J → ℚ
  bit : Mode L C J → Bit C → ℚ
  time : L → ℚ
  lat : W → ℚ

def Coherent (D : Tests L W J) (F : Row L W C J) : Prop :=
  (∀ (m n : (L × C) ⊕ J) i, F.bit (.inr m) (.inr i) = F.bit (.inr n) (.inr i)) ∧
  (∀ j k, D.kind j = D.kind k →
    F.bit (cal L C j) (.inl false) = F.bit (cal L C k) (.inl false))

def Row.vec (F : Row L W C J) : Vec L W ℚ :=
  ⟨fun l => F.bit (.inl l) (.inl false), F.time, F.lat⟩

def timer [Fintype L] (a : L → ℚ) (t : L → ℤ) : ℚ := ∑ l, a l * (t l : ℚ)

def extra [Fintype L] [Fintype W] (D : Tests L W J) (F : Row L W C J) : Mode L C J → ℚ
  | .inl _ => 0
  | .inr (.inl h) => F.bit (.inl h.1) (.inr h.2)
  | .inr (.inr j) => QPacket.dot F.vec (D.shift j)

def score [Fintype L] [Fintype W] [Fintype C] (D : Tests L W J)
    (F : Row L W C J) (m : Mode L C J) (b : Cube C) (r : Bool) (t : L → ℤ) : ℚ :=
  F.base m + lin (F.bit m) b + (if r then extra D F m else 0) + timer F.time t

def Right [Fintype L] [Fintype W] [Fintype C] [DecidableEq L]
    (D : Tests L W J) {I : Type} (F : I → Row L W C J) : Prop :=
  ∀ m b r t, Chart m b r → ((∀ i, 0 ≤ score D (F i) m b r t) ↔ Listed m b r t)

end QChart

