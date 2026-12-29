import QBook
import QChart

/-! Obligations of the rows before addition of the projection slacks. -/
namespace QChart
open QCube QPacket

variable {L W C J : Type}

abbrev Pin (L C J : Type) := ((L × C) × Bool) ⊕ (J × L)
abbrev Duty (L C J : Type) := Pin L C J × Bool

def target : Duty L C J → L
 | (.inl ((l,_),_),_) => l
 | (.inr (_,l),_) => l

def prescribe [DecidableEq L] (d : Duty L C J) (l : L) : Option (Bit C × Bool) :=
  match d.1 with
  | .inl ((l',j),v) => if l = l' then some (.inr j,v) else none
  | .inr _ => none

def mainSide (v : Bool) : Aux L C → Bool
  | .inl _ => v
  | .inr u => decide (v = u)

variable [Fintype L] [Fintype C] [Fintype W] [DecidableEq L] [DecidableEq C]

def Valid (D : Tests L W J) (F : Row L W C J) : Prop :=
  Coherent D F ∧ ∀ m b r t, Chart m b r → Listed m b r t → 0 ≤ score D F m b r t

def Primary (D : Tests L W J) (Q : ℤ) (P : Bool → Row L W C J) : Prop :=
  (∀ s, Valid D (P s)) ∧
  (∀ m : (L × C) ⊕ J, ∀ s,
    score D (P s) (.inr m) (peak (mainSide s (auxType D m))) false 0 < 0) ∧
  (∀ l b (z : ℤ), (∀ s, 0 ≤ score D (P s) (.inl l) b false (Pi.single l z)) →
    |z| ≤ Q ∧ (∀ s, b ≠ peak s) ∧ (zeroTail b → z = 0))

def Uses (sw : L → Label C) (ax : Aux L C → Label C) (D : Tests L W J) :
    Mode L C J → Label C :=
  Sum.elim sw (fun m => ax (auxType D m))

def SameTail (ax : Aux L C → Label C) : Prop :=
  ∀ a a' j, (ax a).val (.inr j) = (ax a').val (.inr j)

def Other (ax : Aux L C → Label C) : Prop :=
  ∀ a, ¬ zeroTail (ax a).val

def Reject (D : Tests L W J) (Q : ℤ) (F : Row L W C J)
    (sw : L → Label C) (ax : Aux L C → Label C) : Prop :=
  (∀ l (z : ℤ), |z| ≤ Q →
    score D F (.inl l) (sw l).val false (Pi.single l z) < 0) ∧
  ∀ m : (L × C) ⊕ J, score D F (.inr m) (ax (auxType D m)).val false 0 < 0

def Ordinary (D : Tests L W J) (Q : ℤ) (F : Row L W C J)
    (sw : L → Label C) (ax : Aux L C → Label C) (sg : L → Bool) : Prop :=
  Valid D F ∧ Reject D Q F sw ax ∧
    ∀ l b, weight b % 2 = 0 → nextTo b (sw l) → ∀ z : ℤ,
    0 ≤ score D F (.inl l) b false (Pi.single l z) →
    (if sg l then z ≤ 2 else -2 ≤ z)

def Dormant (D : Tests L W J) (Q : ℤ) (F : Row L W C J)
    (sw : L → Label C) (ax : Aux L C → Label C) : Prop :=
  Valid D F ∧ Reject D Q F sw ax ∧ F.time = 0

def Reserve (D : Tests L W J) (Q : ℤ) (P : Duty L C J → Row L W C J)
    (sw : Duty L C J → L → Label C) (ax : Duty L C J → Aux L C → Label C) : Prop :=
  (∀ d, Valid D (P d) ∧ Reject D Q (P d) (sw d) (ax d)) ∧
  (∀ m b r t, Chart m b r → (∀ d, 0 ≤ score D (P d) m b r t) →
    match m with
    | .inl l => ∀ k, k ≠ l → t k = 0
    | .inr _ => t = 0)

end QChart

