import QReserveCore
import QOrdinaryWeight

/-! Pay for a displacement only on the private initial bits. -/
namespace QChart.Reserved
open QCube QPacket Hamming

variable {L W C J : Type} [Fintype C]

def pay (m : (L × C) ⊕ J) (e : ℚ) : Bit C → ℚ
  | .inr _ => 2
  | .inl true => 2 + max 0 (-e)
  | .inl false => match m with
    | .inl _ => 2 + max 0 (-e)
    | .inr _ => 2

omit [Fintype C] in
theorem pay_two (m : (L × C) ⊕ J) (e : ℚ) (z : Bit C) : 2 ≤ pay m e z := by
  have h := le_max_left (0 : ℚ) (-e)
  rcases z with (_ | _) | _
  · cases m <;> simp only [pay] <;> linarith
  · simp only [pay]
    linarith
  · exact le_rfl

theorem three_bound (o : Label C) (w : Bit C → ℚ) (b : Cube C)
    (hn : ∀ j, 0 ≤ w j) (hw : ∀ j, w j ≤ 3) : dist o w b + 1 < speed C := by
  have h := dist_le o w b hn
  have hu : (∑ j, w j) ≤ ∑ _ : Bit C, (3:ℚ) := Finset.sum_le_sum (fun j _ => hw j)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  unfold speed
  linarith only [h,hu,Nat.cast_nonneg (α := ℚ) (Fintype.card (Bit C))]

private theorem cost_peak (m : (L × C) ⊕ J) (e : ℚ) (o : Label C)
    (pair : ∀ b, o.val (.inl b) = false) (s : Bool)
    (ok : Chart (.inr m) (peak s) true) :
    dist o (pay m e) (peak s) =
      dist o (fun _ => 2) (peak s) + max 0 (-e) := by
  have eq : pay m e (.inl s) = 2 + max 0 (-e) := by
    rcases m with h|j
    · cases s <;> rfl
    · cases s
      · rcases ok with h|h
        · contradiction
        · have h' := congrFun h (.inl true)
          contradiction
      · rfl
  unfold dist
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_bool]
  have eqt : (∑ j : C, if peak (C := C) s (.inr j) = o.val (.inr j) then 0
      else pay m e (.inr j)) =
      ∑ j : C, if peak (C := C) s (.inr j) = o.val (.inr j) then 0 else (2:ℚ) := by
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [eqt]
  cases s <;> simp [pair,peak,eq] <;> ring

omit [Fintype C] in
private theorem displaced (m : (L × C) ⊕ J) (b : Cube C)
    (ch : Chart (.inr m) b true) : ∃ s, b = peak s := by
  rcases ch with h | h
  · contradiction
  · rcases m with g|j
    · rcases h with e | e
      · exact ⟨false,e⟩
      · exact ⟨true,e⟩
    · exact ⟨true,h⟩

theorem accept_aux (m : (L × C) ⊕ J) (e : ℚ) (o : Label C)
    (pair : ∀ b, o.val (.inl b) = false) (b : Cube C) (r : Bool)
    (ch : Chart (.inr m) b r) (listed : r = false ∧ weight b % 2 = 0 ∨ r = true) :
    0 ≤ dist o (pay m e) b - 1 + (if r then e else 0) := by
  rcases listed with ⟨rfl,h⟩ | rfl
  · have k := dist_even o _ b h 2 (by norm_num) (pay_two m e)
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · obtain ⟨s,rfl⟩ := displaced m b ch
    rw [cost_peak m e o pair s ch, ite_eq_left rfl]
    have h : (2:ℚ) ≤ dist o (fun _ => 2) (peak s) :=
      dist_ge o (fun _ => 2) (peak s) (by intros; norm_num) (.inl s) (by simp [peak,pair])
    linarith only [h,le_max_right (0:ℚ) (-e)]

theorem small_aux (m : (L × C) ⊕ J) (e : ℚ) (o : Label C)
    (pair : ∀ b, o.val (.inl b) = false) (b : Cube C) (r : Bool)
    (ch : Chart (.inr m) b r)
    (lim : if r then e ≤ 1 else -1 ≤ e) :
    dist o (pay m e) b - 1 + (if r then e else 0) < speed C := by
  cases r
  · change -1 ≤ e at lim
    have h : max 0 (-e) ≤ 1 := max_le (by norm_num) (by linarith)
    have hp (j : Bit C) : pay m e j ≤ 3 := by
      rcases j with (_|_)|_
      · cases m <;> simp only [pay] <;> linarith
      · simp only [pay]
        linarith
      · change (2:ℚ) ≤ 3
        norm_num
    have u := three_bound o _ b (fun j => le_trans (by norm_num) (pay_two m e j)) hp
    simp only [Bool.false_eq_true,ite_false]
    linarith
  · change e ≤ 1 at lim
    obtain ⟨s,rfl⟩ := displaced m b ch
    rw [cost_peak m e o pair s ch, ite_eq_left rfl]
    have u := three_bound o (fun _ => 2) (peak s) (by intros; norm_num) (by intros; norm_num)
    have h : max 0 (-e) ≤ 1-e := max_le (by linarith) (by linarith)
    linarith only [u,h]

end QChart.Reserved
