import QPacket
import Scheme
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparisons using two independent physical slots and exact natural gates. -/
namespace QPacket.Encoding

def Same (a b c d : ℚ) : Prop :=
  ∃ n, Window n a b ∧ Window n c d

def Side (p : Bool) (a b x y : ℚ) : Prop :=
  0 < x ∧ 0 < y ∧ (if p then a < x ∧ y < b else x < a ∧ b < y)

theorem num_pos {n : ℕ} {a b : ℚ} (h : Window n a b) : 0 < a :=
  lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) h.1.le) h.2.1

theorem window_unique {n m : ℕ} {a b : ℚ} (h : Window n a b) (g : Window m a b) :
    n = m := by
  have hb := h.1
  rcases lt_trichotomy n m with r|r|r
  · have : (n : ℚ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m from r)
    linarith only [mul_le_mul_of_nonneg_right this hb.le, h.2.2, g.2.1]
  · exact r
  · have : (m : ℚ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n from r)
    linarith only [mul_le_mul_of_nonneg_right this hb.le, g.2.2, h.2.1]

private theorem interval {n m : ℕ} {a b x y z w : ℚ}
    (h : Window n x y) (g : Window m z w)
    (lo : Side false a b x y) (hi : Side true a b z w) :
    n ≤ m ∧ (n = m → Window n a b) := by
  simp only [Side, Bool.false_eq_true, ↓reduceIte] at lo hi
  have hb := lt_trans hi.2.1 hi.2.2.2
  have l : (n : ℚ) * b < a := by
    linarith only [h.2.1, lo.2.2.1, mul_le_mul_of_nonneg_left lo.2.2.2.le (Nat.cast_nonneg n)]
  have u : a < ((m : ℚ)+1)*b := by
    linarith only [g.2.2, hi.2.2.1,
      mul_le_mul_of_nonneg_left hi.2.2.2.le (show (0 : ℚ) ≤ m + 1 by positivity)]
  constructor
  · by_contra! r
    have : (m : ℚ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n from r)
    linarith only [l,u,mul_le_mul_of_nonneg_right this hb.le]
  · rintro rfl
    exact ⟨hb,l,u⟩

theorem same_of_slots {a b c d : ℚ}
    (h : ∀ p : Bool, ∃ x y z w, Side p a b x y ∧ Side (!p) c d z w ∧ Same x y z w) :
    Same a b c d := by
  obtain ⟨_,_,_,_,l,r,n,h₁,h₂⟩ := h false
  obtain ⟨_,_,_,_,l',r',m,g₁,g₂⟩ := h true
  obtain ⟨e,f⟩ := interval h₁ g₁ l l'
  obtain ⟨e',f'⟩ := interval g₂ h₂ r' r
  have eq := le_antisymm e e'
  exact ⟨n, f eq, eq.symm ▸ f' eq.symm⟩

private theorem move {n : ℕ} {a b : ℚ} (h : Window n a b) (p : Bool) :
    ∃ x y, Side p a b x y ∧ Window n x y := by
  have ha := num_pos h
  obtain ⟨hb,hl,hu⟩ := h
  have hn : 0 ≤ (n : ℚ) := Nat.cast_nonneg n
  cases p
  · let x := (a+(n:ℚ)*b)/2
    let y := b+(a-(n:ℚ)*b)/(4*((n:ℚ)+1))
    have hh : b < y := lt_add_of_pos_right b (div_pos (sub_pos.mpr hl) (by positivity))
    have hx : x < a := by dsimp [x]; linarith
    have hy : 0 < y := hb.trans hh
    have id : 4*((n:ℚ)+1)*(y-b)=a-(n:ℚ)*b := by
      dsimp [y]; rw [add_sub_cancel_left]; field_simp
    refine ⟨x,y,⟨by unfold x; positivity,hy,hx,hh⟩,hy,?_,?_⟩
    · unfold x
      linarith only [id,hh,hl]
    · linarith only [hx,hu,mul_le_mul_of_nonneg_left hh.le (show 0 ≤ (n:ℚ)+1 by positivity)]
  · let x := (a+((n:ℚ)+1)*b)/2
    let y := b-(((n:ℚ)+1)*b-a)/(4*((n:ℚ)+1))
    have hh : y < b := sub_lt_self b (div_pos (sub_pos.mpr hu) (by positivity))
    have hx : a < x := by dsimp [x]; linarith
    have id : 4*((n:ℚ)+1)*(b-y)=((n:ℚ)+1)*b-a := by
      dsimp [y]; rw [sub_sub_cancel]; field_simp
    have hy : 0 < y := by
      by_contra! r
      linarith only [id,ha,hb,mul_nonneg hn hb.le,mul_nonpos_of_nonneg_of_nonpos hn r,r]
    refine ⟨x,y,⟨ha.trans hx,hy,hx,hh⟩,hy,?_,?_⟩
    · linarith only [hx,hl,mul_le_mul_of_nonneg_left hh.le hn]
    · unfold x
      linarith only [id,hu]

theorem slots_of_same {a b c d : ℚ} (h : Same a b c d) (p : Bool) :
    ∃ x y z w, Side p a b x y ∧ Side (!p) c d z w ∧ Same x y z w := by
  obtain ⟨n,f,g⟩ := h
  obtain ⟨x,y,l,hx⟩ := move f p
  obtain ⟨z,w,r,hz⟩ := move g (!p)
  exact ⟨x,y,z,w,l,r,n,hx,hz⟩

end QPacket.Encoding
