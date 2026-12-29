import QGrid
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Evaluation of a single physical linear form in every local chart. -/
namespace QGrid.Coordinates
open QChart QCube QPacket

variable {L W C J : Type}

def restrictRow (D : Tests L W J) (c : Ix L W C J → ℚ) (a : L → ℚ) : Row L W C J where
  base m := c (sel m)
  bit m i := c (address D m i)
  time := a
  lat w := c (wt w)

theorem consistent (D : Tests L W J) (c : Ix L W C J → ℚ) (a : L → ℚ) :
    Coherent D (restrictRow D c a) := by
  constructor
  · rintro (m | m) (n | n) i <;> rfl
  · intro j k e
    change c (et (D.kind j)) = c (et (D.kind k))
    rw [e]

variable [Fintype L] [Fintype W] [Fintype C] [Fintype J]

/-- Combine the physical coordinates in blocks without decomposing each selector. -/
theorem blocks (f : Ix L W C J → ℚ) :
    ∑ i, f i =
      (∑ m, f (sel m)) + ((∑ l, ∑ i, f (sw l i)) +
      ((∑ h, ∑ u, f (sy h u)) + ((∑ i, f (ct i)) +
      ((∑ u, f (et u)) + ((∑ j, f (dt j)) + (∑ w, f (wt w))))))) := by
  simp only [Ix, Mode, Bit, Fintype.sum_sum_type, Fintype.sum_prod_type]

def fromCoeffs (c : Ix L W C J → ℚ) : Plane L W C J where
  toFun z := ∑ i, c i * (z i : ℚ)
  map_zero' := by simp
  map_add' z u := by simp [mul_add, Finset.sum_add_distrib]

theorem expand {I : Type} [Fintype I] [DecidableEq I] (g : (I → ℤ) →+ ℚ) (z : I → ℤ) :
    g z = ∑ i, g (Pi.single i 1) * (z i : ℚ) := by
  have identity : (∑ i, (z i) • (Pi.single i 1 : I → ℤ)) = z := by
    funext j
    let get : (I → ℤ) →+ ℤ := ⟨⟨fun x => x j, rfl⟩, fun _ _ => rfl⟩
    change get (∑ i, (z i) • (Pi.single i 1 : I → ℤ)) = z j
    rw [map_sum, Finset.sum_eq_single j]
    · simp [get]
    · intro i _ ne
      simp [get, ne.symm]
    · simp
  calc
    _ = g (∑ i, (z i) • (Pi.single i 1 : I → ℤ)) := congrArg g identity.symm
    _ = _ := by simp [map_zsmul, zsmul_eq_mul, mul_comm]

theorem cast_bit (x : Bool) : (Zval x : ℚ) = val x := by
  cases x <;> simp [Zval, val]

variable [DecidableEq L] [DecidableEq C] [DecidableEq J]
variable (D : Tests L W J) (c : Ix L W C J → ℚ) (a : L → ℚ)

private theorem eval_gate (l : L) (b : Cube C) (r : Bool) (t : L → ℤ) :
    slack (fromCoeffs c, a) (point D (.inl l) b r) (times (C := C) D (.inl l) r t) =
      score D (restrictRow D c a) (.inl l) b r t := by
  change (∑ i, c i * (point D (.inl l) b r i : ℚ)) + _ = _
  rw [blocks]
  simp [sel, sw, sy, ct, et, dt, wt, point, times, cast_bit, score, restrictRow,
    lin, extra, address, mul_ite, timer]

private theorem eval_sync (h : L × C) (b : Cube C) (r : Bool) (t : L → ℤ) :
    slack (fromCoeffs c, a) (point D (.inr (.inl h)) b r) (times D (.inr (.inl h)) r t) =
      score D (restrictRow D c a) (.inr (.inl h)) b r t := by
  change (∑ i, c i * (point D (.inr (.inl h)) b r i : ℚ)) + _ = _
  rw [blocks]
  cases r <;> simp [sel, sw, sy, ct, et, dt, wt, point, times, cast_bit, score, restrictRow,
    lin, extra, address, mul_ite, timer, Fintype.sum_sum_type, Bit,
    ite_and, val]
  ring

private theorem eval_cal (j : J) (b : Cube C) (r : Bool) (t : L → ℤ) :
    slack (fromCoeffs c, a) (point D (.inr (.inr j)) b r) (times (C := C) D (.inr (.inr j)) r t) =
      score D (restrictRow D c a) (.inr (.inr j)) b r t := by
  change (∑ i, c i * (point D (.inr (.inr j)) b r i : ℚ)) + _ = _
  rw [blocks]
  cases r <;> simp [sel, sw, sy, ct, et, dt, wt, point, times, cast_bit, score, restrictRow,
    lin, extra, address, mul_ite, Fintype.sum_sum_type, Bit, val,
    QPacket.dot, Row.vec, timer, mul_add, Finset.sum_add_distrib] <;> ring

theorem eval_row (m : Mode L C J) (b : Cube C) (r : Bool) (t : L → ℤ) :
    slack (fromCoeffs c, a) (point D m b r) (times D m r t) =
      score D (restrictRow D c a) m b r t := by
  rcases m with l | h | j
  · exact eval_gate _ _ _ _ _ _ _
  · exact eval_sync _ _ _ _ _ _ _
  · exact eval_cal _ _ _ _ _ _ _

end QGrid.Coordinates
