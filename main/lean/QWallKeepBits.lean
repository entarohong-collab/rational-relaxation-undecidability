import QRequests

/-! Evaluation of the bounded bit coordinates on all admissible charts. -/
namespace QWall.Keeping
open QGrid QChart QCube QPacket

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype J]
    [DecidableEq L] [DecidableEq C] [DecidableEq J] (D : Tests L W J)

theorem limits (b : Bool) : 0 ≤ Zval b ∧ Zval b ≤ 1 := by
  cases b <;> decide

theorem hit {a b : ℤ} (h : 0 ≤ a ∧ a ≤ b) (s : Bool) : 0 ≤ bound a b s := by
  cases s <;> simp [bound,h.1,h.2]

theorem box_if (p : Prop) [Decidable p] (b : Bool) :
    0 ≤ (if p then Zval b else 0) ∧
      (if p then Zval b else 0) ≤ (if p then (1:ℤ) else 0) := by
  split <;> simp [limits]

@[simp] theorem up (m : Mode L C J) (b : Cube C) (r : Bool) :
    U (point D m b r) = Sum.elim (fun _ => 0) (fun _ => 1) m := by
  cases m <;> simp [U,point]

omit [Fintype L] [Fintype C] in
@[simp] theorem zp (m : Mode L C J) (b : Cube C) (r : Bool) :
    Z (point D m b r) = match m with
    | .inr (.inr _) => 1
    | _ => 0 := by
  rcases m with l|(h|j) <;> simp [Z,point,cal]

omit [Fintype L] [Fintype C] in
@[simp] theorem tag (m : Mode L C J) (b : Cube C) (r : Bool) :
    tags (point D m b r) = match m with
    | .inr (.inr _) => Zval (b (.inl true))
    | _ => 0 := by
  rcases m with l|(h|j) <;> simp [tags,point]

omit [Fintype L] [Fintype C] in
@[simp] theorem kind (m : Mode L C J) (b : Cube C) (r v : Bool) :
    Zkind D (point D m b r) v = match m with
    | .inr (.inr j) => if D.kind j = v then 1 else 0
    | _ => 0 := by
  rcases m with l|(h|j)
  · simp [Zkind,point,cal]
  · simp [Zkind,point,cal]
  · unfold Zkind
    rw [Finset.sum_eq_single j]
    · simp [point,cal]
    · intro k _ h
      simp [point,cal,Ne.symm h]
    · simp

theorem bit_bounds (m : Mode L C J) (b : Cube C) (r : Bool) (k : Slot L C J) :
    0 ≤ atBit (point D m b r) k ∧
      atBit (point D m b r) k ≤ topBit D (point D m b r) k := by
  rcases k with l|⟨h,v⟩|c|j|v <;> rcases m with l'|(h'|j') <;>
    simp only [atBit,topBit,up,kind,Sum.elim_inl,Sum.elim_inr] <;>
    simp [point,cal,sync] <;> first | apply box_if | exact limits _

theorem spaces (m : Mode L C J) (b : Cube C) (r : Bool) (i : C ⊕ Bool) :
    0 ≤ space (point D m b r) i := by
  have hx := limits (b (.inl false))
  have hy := limits (b (.inl true))
  rcases i with c | (_|_)
  · have h := limits (b (.inr c))
    rcases m with l|(h'|j) <;> simp only [space,up] <;> simp [point,h.2]
  · rcases m with l|(h'|j) <;> simp only [space,tag] <;> simp [hy.1]
  · rcases m with l|(h'|j)
    · simp only [space,zp]
      simp [point]
    · simp only [space,zp]
      simp [point]
    · simp only [space,zp]
      cases e : D.kind j <;> simp [point,e,hx.2]

omit [Fintype L] [Fintype C] in
theorem tag_le (m : Mode L C J) (b : Cube C) (r : Bool) (j : J) :
    point D m b r (dt j) ≤ tags (point D m b r) := by
  rcases m with l|(h|k) <;> rw [tag] <;> simp [point]
  split <;> simp [limits]

end QWall.Keeping
