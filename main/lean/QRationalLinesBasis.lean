import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith

/-! One rational linear functional preserving finitely many sign tests. -/
namespace Q21
open Filter Topology

namespace LineSigns

variable {I : Type}

noncomputable def realEval (B : Module.Basis I ℚ ℝ) (x : ℝ) (a : I → ℝ) : ℝ :=
  ∑ j ∈ (B.repr x).support, (B.repr x j : ℝ) * a j

theorem at_basis (B : Module.Basis I ℚ ℝ) (x : ℝ) : realEval B x B = x := by
  simpa only [realEval, Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def] using
    B.linearCombination_repr x

theorem cont (B : Module.Basis I ℚ ℝ) (x : ℝ) : Continuous (realEval B x) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

noncomputable def ratEval (B : Module.Basis I ℚ ℝ) (a : I → ℚ) : ℝ →ₗ[ℚ] ℚ :=
  (Finsupp.linearCombination ℚ a).comp B.repr.toLinearMap

theorem cast_eval (B : Module.Basis I ℚ ℝ) (a : I → ℚ) (x : ℝ) :
    (ratEval B a x : ℝ) = realEval B x (fun j => (a j : ℝ)) := by
  simp [ratEval, realEval, Finsupp.linearCombination_apply, Finsupp.sum]

theorem signs {A : Type} [Fintype A] (B : Module.Basis I ℚ ℝ) (p : A → ℝ) :
    ∃ g : ℝ →ₗ[ℚ] ℚ, ∀ i, 0 ≤ p i ↔ 0 ≤ g (p i) := by
  let U := {a : I → ℝ | ∀ i, p i ≠ 0 → 0 < p i * realEval B (p i) a}
  have op : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    change ∀ᶠ b in 𝓝 a, ∀ i, p i ≠ 0 → 0 < p i * realEval B (p i) b
    refine eventually_all.mpr fun i => ?_
    by_cases hi : p i = 0
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    have hp : ∀ᶠ b in 𝓝 a, 0 < p i * realEval B (p i) b :=
      (isOpen_lt continuous_const (continuous_const.mul (cont B (p i)))).mem_nhds (ha i hi)
    exact hp.mono fun _ h _ => h
  have ne : U.Nonempty := by
    refine ⟨B, fun i hi => ?_⟩
    rw [at_basis]
    exact mul_self_pos.mpr hi
  let f : I → ℚ → ℝ := fun _ r => r
  have dense : DenseRange (Pi.map f) := DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨a, ha⟩ := dense.exists_mem_open op ne
  refine ⟨ratEval B a, fun i => ?_⟩
  by_cases hi : p i = 0
  · simp [hi]
  have hp : 0 < p i * (ratEval B a (p i) : ℝ) := by
    rw [cast_eval]
    exact ha i hi
  rw [← Rat.cast_nonneg (K := ℝ)]
  rcases mul_pos_iff.mp hp with h | h
  · exact iff_of_true h.1.le h.2.le
  · exact iff_of_false (not_le.mpr h.1) (not_le.mpr h.2)

end LineSigns

theorem rational_signs {A : Type} [Fintype A] (p : A → ℝ) :
    ∃ g : ℝ →ₗ[ℚ] ℚ, ∀ i, 0 ≤ p i ↔ 0 ≤ g (p i) :=
  LineSigns.signs (Module.Basis.ofVectorSpace ℚ ℝ) p

end Q21
