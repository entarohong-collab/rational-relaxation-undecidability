import QWalls

namespace QWall
open QChart QGrid QCube QPacket

variable {L W C J : Type} [DecidableEq L]

def onVar (p : Var L W) (l : L) (b : Bool) : Option (Bit C × Bool) :=
  match p with
  | .inl l' => if l' = l then some (.inl false,b) else none
  | .inr _ => none

def askGate : Caps L W C J → L → Option (Bit C × Bool)
  | .inl (.inl l',b), l => if l' = l then some (.inl true,b) else none
  | .inr (.inl (h,i)), l =>
      if h.1 = l then some (.inr h.2, match i with
        | .inr t => decide (t ≠ 0)
        | .inl _ => true) else none
  | .inr (.inr (.inl (p,_,b))), l => onVar p l b
  | .inr (.inr (.inr (_,some p,b))), l => onVar p l b
  | _, _ => none

def askTail : Caps L W C J → Option (C × Bool)
  | .inl (.inr (.inr (.inl c)),b) => some (c,b)
  | .inr (.inl (_,.inl c)) => some (c,true)
  | .inr (.inr (.inl (_,.inl c,_))) => some (c,true)
  | _ => none

def askPair : Caps L W C J → Bool
  | .inl (_,b) => b
  | .inr (.inl (_,.inr i)) => decide (i = 2)
  | .inr (.inr (.inl (_,.inr b,_))) => b
  | _ => false

def wishes (L W C J : Type) [DecidableEq L] : Wishes L C (Caps L W C J) :=
  ⟨askGate,askTail,fun k _ => askPair k⟩

variable [Fintype J]
  [DecidableEq C] [DecidableEq J]

variable [Fintype L] [Fintype C] in
@[simp] theorem up_gate (D : Tests L W J) (l : L) (b : Cube C) (r : Bool) :
    U (point D (.inl l) b r) = 0 := by simp [U,point]
variable [Fintype L] [Fintype C] in
@[simp] theorem up_aux (D : Tests L W J) (a : (L × C) ⊕ J) (b : Cube C) (r : Bool) :
    U (point D (.inr a) b r) = 1 := by simp [U,point]

@[simp] theorem z_gate (D : Tests L W J) (l : L) (b : Cube C) (r : Bool) :
    Z (point D (.inl l) b r) = 0 := by simp [Z,cal,point]
@[simp] theorem z_sync (D : Tests L W J) (h : L × C) (b : Cube C) (r : Bool) :
    Z (point D (sync J h) b r) = 0 := by simp [Z,cal,sync,point]
@[simp] theorem z_cal (D : Tests L W J) (j : J) (b : Cube C) (r : Bool) :
    Z (point D (cal L C j) b r) = 1 := by simp [Z,cal,point]

@[simp] theorem zk_gate (D : Tests L W J) (l : L) (b : Cube C) (r u : Bool) :
    Zkind D (point D (.inl l) b r) u = 0 := by simp [Zkind,cal,point]
@[simp] theorem zk_sync (D : Tests L W J) (h : L × C) (b : Cube C) (r u : Bool) :
    Zkind D (point D (sync J h) b r) u = 0 := by simp [Zkind,cal,sync,point]
@[simp] theorem zk_cal (D : Tests L W J) (j : J) (b : Cube C) (r u : Bool) :
    Zkind D (point D (cal L C j) b r) u = if D.kind j = u then 1 else 0 := by
  unfold Zkind
  rw [Finset.sum_eq_single j] <;> simp [cal,point]
  intro k hk
  simp [Ne.symm hk]

@[simp] theorem tags_gate (D : Tests L W J) (l : L) (b : Cube C) (r : Bool) :
    tags (point D (.inl l) b r) = 0 := by simp [tags,point]
@[simp] theorem tags_sync (D : Tests L W J) (h : L × C) (b : Cube C) (r : Bool) :
    tags (point D (sync J h) b r) = 0 := by simp [tags,point]
@[simp] theorem tags_cal (D : Tests L W J) (j : J) (b : Cube C) (r : Bool) :
    tags (point D (cal L C j) b r) = Zval (b (.inl true)) := by
  simp [tags,point]

end QWall

