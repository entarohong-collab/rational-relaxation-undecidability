import QClip
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The inequalities on the coordinates other than time. -/
namespace QWall
open QChart QGrid QCube QPacket

abbrev Slot (L C J : Type) := L ⊕ ((L × C) × Bool) ⊕ C ⊕ J ⊕ Bool
abbrev Var (L W : Type) := L ⊕ W
abbrev Caps (L W C J : Type) :=
  (Slot L C J × Bool) ⊕ ((L × C) × (C ⊕ Fin 3)) ⊕
  (Var L W × (C ⊕ Bool) × Bool) ⊕ (J × Option (Var L W) × Bool)

variable {L W C J : Type}

def bound (v u : ℤ) (side : Bool) : ℤ := if side then u - v else v

def y (z : Ground L W C J) : Var L W → ℤ
  | .inl l => z (sw l (.inl false))
  | .inr w => z (wt w)

def room (z : Ground L W C J) : Var L W → ℤ
  | .inl l => z (sel (.inl l))
  | .inr _ => 0

def comp (D : Tests L W J) (j : J) : Var L W → ℤ :=
  Sum.elim (D.shift j).a (D.shift j).w

def atBit (z : Ground L W C J) : Slot L C J → ℤ
  | .inl l => z (sw l (.inl true))
  | .inr (.inl (h,b)) => z (sy h b)
  | .inr (.inr (.inl c)) => z (ct c)
  | .inr (.inr (.inr (.inl j))) => z (dt j)
  | .inr (.inr (.inr (.inr b))) => z (et b)

variable [Fintype L] [Fintype C] [Fintype J]

def U (z : Ground L W C J) : ℤ := ∑ h : (L × C) ⊕ J, z (sel (.inr h))
def Z (z : Ground L W C J) : ℤ := ∑ j, z (sel (cal L C j))
def Zkind (D : Tests L W J) (z : Ground L W C J) (b : Bool) : ℤ :=
  ∑ j, if D.kind j = b then z (sel (cal L C j)) else 0
def tags (z : Ground L W C J) : ℤ := ∑ j, z (dt j)

def topBit (D : Tests L W J) (z : Ground L W C J) : Slot L C J → ℤ
  | .inl l => z (sel (.inl l))
  | .inr (.inl (h,_)) => z (sel (sync J h))
  | .inr (.inr (.inl _)) => U z
  | .inr (.inr (.inr (.inl j))) => z (sel (cal L C j))
  | .inr (.inr (.inr (.inr b))) => Zkind D z b

def space (z : Ground L W C J) : C ⊕ Bool → ℤ
  | .inl c => U z - z (ct c)
  | .inr false => tags z
  | .inr true => Z z - z (et false) - z (et true)

def xcost (z : Ground L W C J) (h : L × C) (i : C ⊕ Fin 3) : ℤ :=
  let x := z (sw h.1 (.inr h.2))
  let u := z (sel (.inl h.1))
  let v := z (sel (sync J h))
  let s := z (sy h false) + z (sy h true)
  match i with
  | .inl c => u + U z - z (ct c) - x
  | .inr j => if j = 0 then x else if j = 1 then u + s - x else u + 2*v - s - x

def eta (D : Tests L W J) (e : J → W) (z : Ground L W C J) (j : J) : ℤ :=
  (D.shift j).w (e j) * z (wt (e j))

def val (D : Tests L W J) (e : J → W) (M : ℤ) (z : Ground L W C J) :
    Caps L W C J → ℤ
  | .inl (k,b) => bound (atBit z k) (topBit D z k) b
  | .inr (.inl (h,i)) => xcost z h i
  | .inr (.inr (.inl (p,h,b))) => bound (y z p) (room z p) b + M * space z h
  | .inr (.inr (.inr (j,q,b))) =>
    (match q with
     | none => bound (eta D e z j) (z (dt j)) b
     | some p => bound (y z p - comp D j p * eta D e z j) (room z p) b)
       + M * (tags z - z (dt j))

theorem val_add (D : Tests L W J) (e : J → W) (M : ℤ)
    (z z' : Ground L W C J) (k : Caps L W C J) :
    val D e M (z + z') k = val D e M z k + val D e M z' k := by
  have hu : U (z+z') = U z + U z' := by simp [U,Finset.sum_add_distrib]
  have hz : Z (z+z') = Z z + Z z' := by simp [Z,Finset.sum_add_distrib]
  have ht : tags (z+z') = tags z + tags z' := by simp [tags,Finset.sum_add_distrib]
  have hk (b : Bool) : Zkind D (z+z') b = Zkind D z b + Zkind D z' b := by
    rw [Zkind, Zkind, Zkind, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  rcases k with ⟨k,b⟩|⟨h,i⟩|⟨p,h,b⟩|⟨j,q,b⟩
  · rcases k with l|⟨h,u⟩|c|j|s <;> cases b <;>
      simp [val, bound, atBit, topBit, hu, hk] <;> ring
  · rcases i with c|i
    · simp [val, xcost, hu]; ring
    · by_cases h0 : i = 0
      · simp [val, xcost, h0]
      by_cases h1 : i = 1 <;> simp [val,xcost,h0,h1] <;> ring
  · rcases h with c|(_|_) <;> cases p <;> cases b <;>
      simp [val, y, space, room, bound, hu, hz, ht] <;> ring
  · rcases q with _|(_|_) <;> cases b <;>
      simp [val, y, room, bound, eta, ht] <;> ring

def plane (D : Tests L W J) (e : J → W) (M : ℤ) (k : Caps L W C J) :
    Band L W C J where
  toFun z := val D e M z k
  map_zero' := by have h := val_add D e M 0 0 k; simp only [zero_add] at h; omega
  map_add' a b := val_add D e M a b k

end QWall

