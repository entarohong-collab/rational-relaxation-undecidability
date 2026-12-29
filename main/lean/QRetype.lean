import QPrimary
import QOrient

/-! Changing the type of a sign test only changes the address of its first
bit. Increasing that coefficient to a common value leaves the second peak
unchanged. -/
namespace QChart.Retype
open QPacket QCube

variable {L W C J : Type} [Fintype L] [Fintype W] [Fintype C] [Fintype J]

def replaceFirst (F : Row L W C J) (m : Mode L C J) (i : Bit C) : ℚ :=
  match m, i with
  | .inr (.inr _), .inl false => ∑ j : J, |F.bit (cal L C j) (.inl false)|
  | _, _ => F.bit m i

def up (F : Row L W C J) : Row L W C J := { F with bit := replaceFirst F }

variable (D E : Tests L W J) (F : Row L W C J)

omit [Fintype L] [Fintype W] [Fintype C] in
theorem up_coherent (u : Coherent E F) : Coherent D (up F) := by
  refine ⟨?_,fun j k _ => rfl⟩
  intro m n i
  have h := u.1 m n i
  rcases m with m|m <;> rcases n with n|n <;> exact h

omit [Fintype L] [Fintype W] [Fintype C] in
theorem increase (m : Mode L C J) (i : Bit C) : F.bit m i ≤ (up F).bit m i := by
  rcases m with l|(_|j) <;> rcases i with (_|_)|c <;> try exact le_rfl
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |F.bit (cal L C k) (.inl false)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

omit [Fintype C] in
theorem same_extra (h : E.shift = D.shift) (m : Mode L C J) :
    extra E F m = extra D (up F) m := by
  rcases m with l|(_|j)
  · rfl
  · rfl
  · change dot F.vec (E.shift j) = dot F.vec (D.shift j)
    rw [h]

theorem up_score (h : E.shift = D.shift) (m : Mode L C J) (b : Cube C) (r : Bool)
    (t : L → ℤ) : score E F m b r t ≤ score D (up F) m b r t := by
  unfold score
  rw [same_extra D E F h]
  have a : lin (F.bit m) b ≤ lin ((up F).bit m) b := by
    unfold lin
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (increase F m i)
      (by cases b i <;> simp [val]))
  exact add_le_add_left (add_le_add_left (add_le_add_right a _) _) _

theorem up_valid [DecidableEq L] (h : E.shift = D.shift) (u : Valid E F) :
    Valid D (up F) :=
  ⟨up_coherent D E F u.1,
    fun m b r t c l => (u.2 m b r t c l).trans (up_score D E F h m b r t)⟩

theorem at_B (j : J) : score D (up F) (cal L C j) (peak true) false 0 =
    score E F (cal L C j) (peak true) false 0 := by
  simp only [score,Bool.false_eq_true,↓reduceIte]
  have eq : lin ((up F).bit (cal L C j)) (peak true) =
      lin (F.bit (cal L C j)) (peak true) := by
    apply Finset.sum_congr rfl
    intro i _
    rcases i with (_|_)|i
    · simp [peak,val]
    · rfl
    · rfl
  rw [eq]
  rfl

end QChart.Retype
