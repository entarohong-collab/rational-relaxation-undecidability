import QChart
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Integer positions before deleting a selector coordinate. Physical time is independent. -/
namespace QGrid
open QChart QCube QPacket

abbrev Ix (L W C J : Type) :=
  Mode L C J ⊕ (L × Bit C) ⊕ ((L × C) × Bool) ⊕ C ⊕ Bool ⊕ J ⊕ W
abbrev Ground (L W C J : Type) := Ix L W C J → ℤ
abbrev Plane (L W C J : Type) := Ground L W C J →+ ℚ
abbrev Band (L W C J : Type) := Ground L W C J →+ ℤ
abbrev Physical (L W C J : Type) := Plane L W C J × (L → ℚ)

variable {L W C J : Type}

abbrev sel (m : Mode L C J) : Ix L W C J := .inl m
abbrev sw (l : L) (i : Bit C) : Ix L W C J := .inr (.inl (l,i))
abbrev sy (h : L × C) (b : Bool) : Ix L W C J := .inr (.inr (.inl (h,b)))
abbrev ct (c : C) : Ix L W C J := .inr (.inr (.inr (.inl c)))
abbrev et (b : Bool) : Ix L W C J := .inr (.inr (.inr (.inr (.inl b))))
abbrev dt (j : J) : Ix L W C J := .inr (.inr (.inr (.inr (.inr (.inl j)))))
abbrev wt (w : W) : Ix L W C J := .inr (.inr (.inr (.inr (.inr (.inr w)))))

def Zval (b : Bool) : ℤ := if b then 1 else 0

def address (D : Tests L W J) : Mode L C J → Bit C → Ix L W C J
  | .inl l, i => sw l i
  | .inr (.inl h), .inl b => sy h b
  | .inr (.inr j), .inl false => et (D.kind j)
  | .inr (.inr j), .inl true => dt j
  | .inr _, .inr c => ct c

section

variable [DecidableEq L] [DecidableEq C] [DecidableEq J]

def point (D : Tests L W J) (m : Mode L C J) (b : Cube C) (r : Bool) : Ground L W C J
  | .inl m' => if m = m' then 1 else 0
  | .inr (.inl (l,i)) =>
    match m with
    | .inl l' => if l' = l then Zval (b i) else 0
    | .inr (.inl h) => if (h.1 = l ∧ (Sum.inr h.2 : Bit C) = i) then Zval r else 0
    | .inr (.inr j) => if i = .inl false then Zval r * (D.shift j).a l else 0
  | .inr (.inr (.inl (h,u))) =>
    match m with
    | .inr (.inl h') => if h' = h then Zval (b (.inl u)) else 0
    | _ => 0
  | .inr (.inr (.inr (.inl c))) =>
    match m with
    | .inl _ => 0
    | .inr _ => Zval (b (.inr c))
  | .inr (.inr (.inr (.inr (.inl u)))) =>
    match m with
    | .inr (.inr j) => if D.kind j = u then Zval (b (.inl false)) else 0
    | _ => 0
  | .inr (.inr (.inr (.inr (.inr (.inl j))))) =>
    match m with
    | .inr (.inr j') => if j' = j then Zval (b (.inl true)) else 0
    | _ => 0
  | .inr (.inr (.inr (.inr (.inr (.inr w))))) =>
    match m with
    | .inr (.inr j) => Zval r * (D.shift j).w w
    | _ => 0

def times (D : Tests L W J) (m : Mode L C J) (r : Bool) (t : L → ℤ) : L → ℤ :=
  fun l => t l + match m with
    | .inr (.inr j) => Zval r * (D.shift j).t l
    | _ => 0

variable [Fintype L] [Fintype C] [Fintype J]

def World (z : Ground L W C J) : Prop := (∑ m : Mode L C J, z (sel m)) = 1

def X (D : Tests L W J) (z : Ground L W C J) (t : L → ℤ) : Prop :=
  ∃ m b r u, Chart m b r ∧ Listed m b r u ∧ z = point D m b r ∧ t = times D m r u

def slack (P : Physical L W C J) (z : Ground L W C J) (t : L → ℤ) : ℚ :=
  P.1 z + timer P.2 t

def Exact (D : Tests L W J) {I : Type} (P : I → Physical L W C J) : Prop :=
  ∀ z t, World z → ((∀ i, 0 ≤ slack (P i) z t) ↔ X D z t)

end

end QGrid

