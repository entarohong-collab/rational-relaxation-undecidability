import QPrimaryCore

/-! A single coherent row cutting the first peak in every calibration layer. -/
namespace QChart
open QCube QPacket PrimaryRows

variable {L W C J : Type}

private def spareBits : Mode L C J → Bit C → ℚ
  | .inl _ => 0
  | .inr (.inl _) => bits 0 1 0
  | .inr (.inr _) => bits (-1) 1 0

private def spareRow : Row L W C J := ⟨0, spareBits, 0, 0⟩

variable [Fintype L] [Fintype W] [Fintype C]

private theorem spare_score (D : Tests L W J) (m : Mode L C J)
    (b : Cube C) (r : Bool) (t : L → ℤ) :
    score D spareRow m b r t = lin (spareBits m) b := by
  have h : extra D (spareRow (C := C)) m = 0 := by
    rcases m with l|h|j <;> simp [extra,spareRow,Row.vec,spareBits,dot]
  rw [score,h]
  simp [spareRow,timer]

/-- Neither the sizes of the displacements nor their signs enter this cut. -/
theorem spare [DecidableEq L] (D : Tests L W J) :
    ∃ Z : Row L W C J, Valid D Z ∧
      ∀ j : J, score D Z (cal L C j) (peak false) false 0 < 0 := by
  refine ⟨spareRow,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rintro (h|j) (k|i) c <;> rfl
  · intro j k _
    rfl
  · intro m b r t ch ht
    rw [spare_score]
    rcases m with l|h|j
    · simp [spareBits,lin]
    · rw [spareBits,decomp]
      simp only [zero_mul,neg_zero,zero_add,one_mul]
      exact Finset.sum_nonneg fun i _ => by cases b (.inr i) <;> simp [val]
    · rw [spareBits]
      rcases ht with ⟨_,ev,_⟩ | ⟨rfl,_⟩
      · by_cases hz : zeroTail b
        · rw [head_only _ _ _ b hz (equal_bits b hz ev),zero_mul]
        · simpa using lower (-1) 1 0 b zero_le_one le_rfl hz
      · have hb : b = peak true := ch.resolve_left (by decide)
        rw [hb,at_peak]
        norm_num
  · intro j
    rw [spare_score]
    norm_num [cal,spareBits,at_peak]

end QChart
