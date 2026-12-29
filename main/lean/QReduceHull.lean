import QReduceBase
import QHull

/-! Convex combinations after deleting one selector. -/
namespace QGrid
open QChart QCube QPacket Deletion

variable {L W J : Type} [Fintype L] [Fintype J]
    [DecidableEq L] [DecidableEq W] [DecidableEq J]

theorem reduced_hull (D : Tests L W J) (l : L) (C : Type) [Fintype C] [DecidableEq C] :
    Q21.closedHull (Reduced D l C) := by
  intro I _ x hx p hn hs a ha
  rw [reduced_iff]
  refine hull_unconditional D (fun i => up l (x i) 1) (fun i => clock l (x i))
    (fun i => (reduced_iff D l (x i)).mp (hx i)) p hn hs _ _ ?_ ?_
  · have total (y : Dim l W C J → ℤ) : ∑ m, (up l y 1 (sel m) : ℝ) = 1 := by
      exact_mod_cast up_sum l y 1
    apply total_unique l
    · rw [total]
      conv_rhs => rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, total, mul_one]
      exact hs.symm
    · intro o ho
      simp only [up_other l _ 1 o ho]
      exact ha (.inl ⟨o, ho⟩)
  · exact fun j => ha (.inr j)

end QGrid
