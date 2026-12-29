import QWallKeepBits

/-! The inactive comparison tail can be one only over the two marked words. -/
namespace QWall.Keeping
open QGrid QChart QCube QPacket

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype J]
    [DecidableEq L] [DecidableEq C] [DecidableEq J] (D : Tests L W J)

omit [Fintype C] [DecidableEq C] in
theorem pair_sum (b : Cube C) (r : Bool) (h : r = false ∨ b = peak false ∨ b = peak true) :
    Zval r ≤ Zval (b (.inl false)) + Zval (b (.inl true)) ∧
    Zval (b (.inl false)) + Zval (b (.inl true)) + Zval r ≤ 2 := by
  rcases h with rfl|rfl|rfl
  · have hf := limits (b (.inl false))
    have ht := limits (b (.inl true))
    change 0 ≤ _ ∧ _ + 0 ≤ _
    omega
  · cases r <;> simp [Zval,peak]
  · cases r <;> simp [Zval,peak]

omit [Fintype C] [DecidableEq C] in
theorem tail_sum (b : Cube C) (r : Bool) (h : r = false ∨ b = peak false ∨ b = peak true)
    (c : C) : Zval (b (.inr c)) + Zval r ≤ 1 := by
  rcases h with rfl|rfl|rfl
  · simpa [show Zval false = 0 from rfl] using (limits (b (.inr c))).2
  · simpa [peak,show Zval false = 0 from rfl] using (limits r).2
  · simpa [peak,show Zval false = 0 from rfl] using (limits r).2

theorem extra_tail (m : Mode L C J) (b : Cube C) (r : Bool) (hc : Chart m b r)
    (h : L × C) (i : C ⊕ Fin 3) : 0 ≤ xcost (point D m b r) h i := by
  rcases m with l|(h'|j)
  · have hh := limits (b (.inr h.2))
    rcases i with c|i <;> simp only [xcost,up] <;>
      simp [point,sync] <;> split_ifs <;> omega
  · change r = false ∨ b = peak false ∨ b = peak true at hc
    by_cases e : h' = h
    · subst h'
      rcases i with c|i
      · have a := tail_sum b r hc c
        simp only [xcost,up]
        simp [point]
        omega
      · have a := pair_sum b r hc
        have hr := limits r
        simp [xcost,point,sync]
        split_ifs <;> omega
    · have ne : ¬ (h'.1 = h.1 ∧ h'.2 = h.2) := fun p => e (Prod.ext p.1 p.2)
      rcases i with c|i
      · have := limits (b (.inr c))
        simp only [xcost,up]
        simp [point,ne]
        omega
      · simp [xcost,point,sync,e,ne]
  · rcases i with c|i
    · have := limits (b (.inr c))
      simp only [xcost,up]
      simp [point]
      omega
    · simp [xcost,point,sync]

end QWall.Keeping
