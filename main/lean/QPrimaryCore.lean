import QRoles
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Common bounds and the two central vertices of each comparison layer. -/
namespace QChart.PrimaryRows
open QCube QPacket

variable {L C : Type}

theorem uniform {I : Type} [Fintype I] (v : I → ℚ) : ∃ q : ℤ, 3 ≤ q ∧ ∀ i, v i ≤ q := by
  obtain ⟨q,hq⟩ := exists_int_gt (∑ i, |v i|)
  refine ⟨max 3 q,le_max_left _ _,fun i => ?_⟩
  have a : |v i| ≤ ∑ j, |v j| :=
    Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have b : (q : ℚ) ≤ (↑(max 3 q) : ℚ) := by exact_mod_cast le_max_right (3 : ℤ) q
  exact ((le_abs_self _).trans a).trans (hq.le.trans b)

theorem margin {I : Type} [Fintype I] (v : I → ℚ) (hv : ∀ i, 0 < v i) :
    ∃ r : ℚ, 0 < r ∧ ∀ i, r < v i := by
  let g : Option I → ℚ := fun i => Option.elim i 1 v
  have h : ∀ i, 0 < g i
    | none => one_pos
    | some i => hv i
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  exact ⟨g i / 2,half_pos (h i), fun j =>
    (half_lt_self (h i)).trans_le (hi (some j) (Finset.mem_univ _))⟩

def bits (a w r : ℚ) : Bit C → ℚ
  | .inl false => a
  | .inl true => -a + r
  | .inr _ => w

variable [Fintype C]

theorem decomp (a w r : ℚ) (b : Cube C) :
    lin (bits a w r) b = a * val (b (.inl false)) + (-a+r) * val (b (.inl true)) +
      ∑ j, w * val (b (.inr j)) := by
  unfold lin
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [bits,add_comm ((-a + r) * _)]

theorem at_peak (a w r : ℚ) (s : Bool) :
    lin (bits a w r) (peak (C := C) s) = if s then -a+r else a := by
  cases s <;> simp [decomp,peak,val]

theorem lower (a w r : ℚ) (b : Cube C) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (ht : ¬ zeroTail b) : w - |a| ≤ lin (bits a w r) b := by
  unfold zeroTail at ht
  obtain ⟨i,hi⟩ := not_forall.mp ht
  have bound : w ≤ ∑ j, w * val (b (.inr j)) := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => w * val (b (.inr j)))
      (fun j _ => mul_nonneg hw (by cases b (.inr j) <;> simp [val])) (Finset.mem_univ i)
    simpa [val,Bool.eq_true_of_not_eq_false hi] using h
  rw [decomp]
  have x := le_abs_self a
  have y := neg_le_abs a
  unfold val at bound
  cases b (.inl false) <;> cases b (.inl true) <;> simp [val] at bound ⊢ <;> linarith

theorem equal_bits (b : Cube C) (hz : zeroTail b) (e : weight b % 2 = 0) :
    b (.inl false) = b (.inl true) := by
  unfold weight at e
  rw [Fintype.sum_sum_type,Fintype.sum_bool] at e
  unfold zeroTail at hz
  simp only [hz,Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,add_zero] at e
  cases h : b (.inl false) <;> cases k : b (.inl true) <;> simp_all

theorem head_only (a w r : ℚ) (b : Cube C) (hz : zeroTail b)
    (e : b (.inl false) = b (.inl true)) :
    lin (bits a w r) b = r * val (b (.inl true)) := by
  unfold zeroTail at hz
  rw [decomp,e]
  simp only [hz,val,Bool.false_eq_true,↓reduceIte,mul_zero,Finset.sum_const_zero]
  ring

omit [Fintype C] in
theorem head_or_peak (b : Cube C) (hz : zeroTail b) (avoid : ∀ s, b ≠ peak s) :
    b (.inl false) = b (.inl true) := by
  by_contra h
  apply avoid (b (.inl true))
  funext i
  rcases i with (_|_)|j
  · cases e : b (.inl false) <;> cases f : b (.inl true) <;> simp_all [peak]
  · cases e : b (.inl true) <;> simp [peak]
  · exact hz j

theorem time_bound {a b : ℚ} {z : ℤ} (hb : 0 < b) (h : 0 ≤ a - b*z)
    {q : ℤ} (hq : a/b ≤ q) : z ≤ q := by
  have u := (div_le_iff₀ hb).mp hq
  have v : (z : ℚ) ≤ q := le_of_mul_le_mul_left (by linarith : b * z ≤ b * q) hb
  exact_mod_cast v

theorem no_int {a b c d : ℚ} {n : ℕ} (ha : Window n a b) (hc : Window n c d)
    (z : ℤ) (h : 0 ≤ -a + b*z) (g : 0 ≤ c - d*z) : False := by
  have l : (n : ℚ) < z := lt_of_mul_lt_mul_right (by linarith [ha.2.1] : (n:ℚ)*b < z*b) ha.1.le
  have u : (z : ℚ) < n+1 := lt_of_mul_lt_mul_right
    (by linarith [hc.2.2] : (z:ℚ)*d < (n+1)*d) hc.1.le
  have l' : (n:ℤ) < z := by exact_mod_cast l
  have u' : z < (n:ℤ)+1 := by exact_mod_cast u
  omega

theorem time_single [Fintype L] [DecidableEq L] (a : L → ℚ) (l : L) (z : ℤ) :
    timer a (Pi.single l z) = a l * z := by
  unfold timer
  rw [Finset.sum_eq_single l]
  · simp
  · intro i _ ne
    simp [ne]
  · simp

end QChart.PrimaryRows
