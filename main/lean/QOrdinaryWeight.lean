import QRoles
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted Hamming distances, with the bit coefficients used also on displaced points. -/
namespace QChart.Hamming
open QCube QPacket

variable {L W C J : Type} [Fintype C]

def coeff (o : Label C) (w : Bit C → ℚ) (i : Bit C) : ℚ :=
  if o.val i then -w i else w i

def dist (o : Label C) (w : Bit C → ℚ) (b : Cube C) : ℚ :=
  ∑ i, if b i = o.val i then 0 else w i

@[simp] theorem dist_self (o : Label C) (w : Bit C → ℚ) : dist o w o.val = 0 := by
  simp [dist]

theorem lin_sub (o : Label C) (w : Bit C → ℚ) (b : Cube C) :
    lin (coeff o w) b - lin (coeff o w) o.val = dist o w b := by
  unfold lin dist
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases e : o.val i <;> cases b i <;> simp [coeff, val, e]

theorem dist_ge (o : Label C) (w : Bit C → ℚ) (b : Cube C)
    (hw : ∀ i, 0 ≤ w i) (i : Bit C) (h : b i ≠ o.val i) : w i ≤ dist o w b := by
  let f (j : Bit C) : ℚ := if b j = o.val j then 0 else w j
  have hnn (j : Bit C) (_ : j ∈ (Finset.univ : Finset (Bit C))) : 0 ≤ f j := by
    unfold f
    split
    · exact le_rfl
    · exact hw j
  have t := Finset.single_le_sum hnn (Finset.mem_univ i)
  have hi : f i = w i := by simp [f, h]
  rw [hi] at t
  exact t

theorem dist_even (o : Label C) (w : Bit C → ℚ) (b : Cube C) (hb : weight b % 2 = 0)
    (r : ℚ) (hr : 0 ≤ r) (hw : ∀ i, r ≤ w i) : r ≤ dist o w b := by
  have h : ∃ i, b i ≠ o.val i := by
    by_contra! bad
    rw [show b = o.val from funext bad, o.property] at hb
    contradiction
  obtain ⟨i, hi⟩ := h
  exact (hw i).trans (dist_ge o w b (fun j => hr.trans (hw j)) i hi)

theorem dist_le (o : Label C) (w : Bit C → ℚ) (b : Cube C) (hw : ∀ i, 0 ≤ w i) :
    dist o w b ≤ ∑ i, w i := by
  apply Finset.sum_le_sum
  intro i _
  split
  · exact hw i
  · exact le_rfl

theorem dist_neighbor [DecidableEq C] (o : Label C) (w : Bit C → ℚ)
    (b : Cube C) (i : Bit C) (h : o.val = QCube.flip b i) : dist o w b = w i := by
  unfold dist
  rw [Finset.sum_eq_single i]
  · simp [h, QCube.flip]
  · intro j _ ne
    simp [h, QCube.flip, ne]
  · simp

theorem dist_peak (o : Label C) (w : Bit C → ℚ) (s : Bool) (ho : ¬ zeroTail o.val)
    (hw : ∀ i, 0 ≤ w i) (r : ℚ) (ht : ∀ j, r ≤ w (.inr j)) : r ≤ dist o w (peak s) := by
  unfold zeroTail at ho
  obtain ⟨j, h⟩ := not_forall.mp ho
  exact (ht j).trans (dist_ge o w (peak s) hw (.inr j) (Ne.symm h))

variable (D : Tests L W J) (sw : L → Label C) (ax : Aux L C → Label C)
    (depth : Mode L C J → ℚ) (w : Mode L C J → Bit C → ℚ)
    (time : L → ℚ) (lat : W → ℚ)

def row : Row L W C J where
  base m := -depth m - lin (coeff (Uses sw ax D m) (w m)) (Uses sw ax D m).val
  bit m := coeff (Uses sw ax D m) (w m)
  time := time
  lat := lat

theorem score_row [Fintype L] [Fintype W]
    (m : Mode L C J) (b : Cube C) (r : Bool) (t : L → ℤ) :
    score D (row D sw ax depth w time lat) m b r t =
    dist (Uses sw ax D m) (w m) b - depth m +
      (if r then extra D (row D sw ax depth w time lat) m else 0) + timer time t := by
  rw [← lin_sub]
  simp only [score, row]
  ring

theorem coherent_row (same : SameTail ax)
    (tails : ∀ (m n : (L × C) ⊕ J) i, w (.inr m) (.inr i) = w (.inr n) (.inr i))
    (front : ∀ j k, D.kind j = D.kind k →
      w (cal L C j) (.inl false) = w (cal L C k) (.inl false)) :
    Coherent D (row D sw ax depth w time lat) := by
  constructor
  · intro m n i
    change coeff (ax (auxType D m)) _ _ = coeff (ax (auxType D n)) _ _
    unfold coeff
    rw [same (auxType D m) (auxType D n) i, tails m n i]
  · intro j k e
    change coeff (ax (.inr (D.kind j))) _ _ = coeff (ax (.inr (D.kind k))) _ _
    unfold coeff
    rw [front j k e, e]

@[simp] theorem timer_zero [Fintype L] : timer time 0 = 0 := by
  simp [timer]

@[simp] theorem timer_one [Fintype L] [DecidableEq L] (l : L) (z : ℤ) :
    timer time (Pi.single l z) = time l * (z : ℚ) := by
  unfold timer
  rw [Finset.sum_eq_single l]
  · simp
  · intro i _ ne
    simp [ne]
  · simp

end QChart.Hamming
