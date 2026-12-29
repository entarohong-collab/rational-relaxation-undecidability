import QPacket
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

/-! A parity cube with two initial coordinates. -/
namespace QCube

abbrev Bit (C : Type) := Bool ⊕ C
abbrev Cube (C : Type) := Bit C → Bool

variable {C : Type}

def zeroTail (b : Cube C) : Prop := ∀ j, b (.inr j) = false

def peak (s : Bool) : Cube C := Sum.elim (fun x => decide (x = s)) (fun _ => false)

def face (e d : Bool) (c : C → Bool) : Cube C :=
  Sum.elim (fun x => if x then d else e) c

def flip [DecidableEq C] (b : Cube C) (i : Bit C) : Cube C :=
  fun j => if j = i then !(b j) else b j

def val (x : Bool) : ℚ := if x then 1 else 0

variable [Fintype C]

def weight (b : Cube C) : ℕ := ∑ i, if b i then 1 else 0

abbrev Label (C : Type) [Fintype C] := { b : Cube C // weight b % 2 = 1 }

def lin (a : Bit C → ℚ) (b : Cube C) : ℚ := ∑ i, a i * val (b i)

def posSide (x : Bool) (w : ℚ) : Prop := if x then w < 0 else 0 < w

def nextTo [DecidableEq C] (b : Cube C) (o : Label C) : Prop :=
  ∃ i, o.val = flip b i

end QCube

