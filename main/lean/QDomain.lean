import QAmbient
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Standard lattice convexity and real affine span of the input. -/
namespace Q21

variable {I : Type}

def lift (x : I → ℤ) : I → ℝ := fun i => (x i : ℝ)

theorem lattice {S : Set (I → ℤ)} (h : closedHull S) (z : I → ℤ) :
    lift z ∈ convexHull ℝ (lift '' S) ↔ z ∈ S := by
  refine ⟨fun hz => ?_, fun hz => subset_convexHull ℝ _ ⟨z,hz,rfl⟩⟩
  obtain ⟨A,inst,p,y,hp,hs,hy,e⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose x hx he using hy
  apply h A x hx p hp hs z
  intro i
  have eq := congrFun e.symm i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eq
  simpa only [← he, lift] using eq

variable [Fintype I]

/-- A rational functional on real vectors restricts to a rational row on lattice points. -/
private theorem restrict_row (p : I → ℤ) (f : (I → ℝ) →ₗ[ℚ] ℚ) :
    ∃ g : Form I, ∀ x, value g x = f (lift x - lift p) := by
  classical
  let e (i : I) : I → ℝ := Pi.single i 1
  refine ⟨(-f (lift p), fun i => f (e i)), fun x => ?_⟩
  have dec : lift x = ∑ i, x i • e i := by
    funext j
    simp [lift, e, Finset.sum_apply, Pi.single_apply]
  rw [map_sub, dec, map_sum]
  simp only [map_zsmul]
  simp [value, sub_eq_add_neg, mul_comm, add_comm]

/-- Restrict the direction space to rationals before separating a missing lattice point. -/
theorem full_span {S : Set (I → ℤ)} (h : spans S) :
    affineSpan ℝ (lift '' S) = ⊤ := by
  classical
  have non : S.Nonempty := by
    by_contra hn
    have bad := h (1,0) (fun x hx => False.elim (hn ⟨x,hx⟩)) 0
    simp [value] at bad
  obtain ⟨p,hp⟩ := non
  let A := affineSpan ℝ (lift '' S)
  have mem (z) (hz : z ∈ S) : lift z ∈ A := subset_affineSpan ℝ _ ⟨z,hz,rfl⟩
  have all (z : I → ℤ) : lift z ∈ A := by
    have hd : lift z - lift p ∈ A.direction := by
      let V := A.direction.restrictScalars ℚ
      change lift z - lift p ∈ V
      by_contra hn
      obtain ⟨f,hf,hV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
      obtain ⟨g,hg⟩ := restrict_row p f
      apply hf
      rw [← hg]
      apply h g
      intro x hx
      rw [hg, ← Submodule.mem_bot ℚ, ← hV]
      exact ⟨_, AffineSubspace.vsub_mem_direction (mem x hx) (mem p hp), rfl⟩
    have hs : lift z - lift p + lift p ∈ A :=
      AffineSubspace.vadd_mem_of_mem_direction hd (mem p hp)
    rwa [sub_add_cancel] at hs
  have h0 : (0 : I → ℝ) ∈ A := by
    have e : lift (0 : I → ℤ) = 0 := by funext i; simp [lift]
    rw [← e]
    exact all 0
  have dir (i : I) : lift (Pi.single i 1) ∈ A.direction := by
    have hi : lift (Pi.single i 1) - 0 ∈ A.direction :=
      AffineSubspace.vsub_mem_direction (all _) h0
    rwa [sub_zero] at hi
  apply top_unique
  intro x _
  have eq : x = ∑ i, x i • lift (Pi.single i 1) := by
    funext j
    simp [lift, Finset.sum_apply, Pi.single_apply]
  have hx : x ∈ A.direction := by
    rw [eq]
    exact A.direction.sum_mem fun i _ => A.direction.smul_mem _ (dir i)
  have hmem : x + 0 ∈ A := AffineSubspace.vadd_mem_of_mem_direction hx h0
  rwa [add_zero] at hmem

end Q21
