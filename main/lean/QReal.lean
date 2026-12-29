import QRationalLines
import QReindex

/-! Real affine systems, their cost under coordinate changes, and transfer on
a finite union of integer lines.  The transfer uses one map for each row. -/
namespace Q21

abbrev RForm (I : Type) := ℝ × (I → ℝ)

def rvalue {I : Type} [Fintype I] (f : RForm I) (x : I → ℤ) : ℝ :=
  f.1 + ∑ i, f.2 i * (x i : ℝ)

def rAtMost {I : Type} [Fintype I] (S : Set (I → ℤ)) (k : ℕ) : Prop :=
  ∃ f : Fin k → RForm I, ∀ x, (∀ i, 0 ≤ rvalue (f i) x) ↔ x ∈ S

namespace RealRows

variable {I I' : Type} [Fintype I] [Fintype I']

def convert (g : ℝ →ₗ[ℚ] ℚ) (f : RForm I) : Form I := (g f.1, fun i => g (f.2 i))

theorem evaluate (g : ℝ →ₗ[ℚ] ℚ) (f : RForm I) (x : I → ℤ) :
    value (convert g f) x = g (rvalue f x) := by
  rw [value, rvalue, map_add, map_sum]
  apply congrArg (g f.1 + ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  change g (f.2 j) * (x j : ℚ) = g (f.2 j * (x j : ℝ))
  rw [mul_comm (f.2 j), ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]

noncomputable def slope (f : RForm I) (v : I → ℤ) : ℝ :=
  ∑ j, f.2 j * (v j : ℝ)

theorem line (f : RForm I) (p v : I → ℤ) (z : ℤ) :
    rvalue f (p + z • v) = rvalue f p + (z : ℝ) * slope f v := by
  simp only [rvalue, slope, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib, add_assoc, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

noncomputable def toReal (f : Form I) : RForm I := (f.1, fun i => f.2 i)

theorem toReal_eval (f : Form I) (x : I → ℤ) :
    rvalue (toReal f) x = (value f x : ℝ) := by simp [rvalue, toReal, value]

def pullReal (e : I ≃ I') (f : RForm I') : RForm I := (f.1, fun i => f.2 (e i))

theorem pullReal_value (e : I ≃ I') (f : RForm I') (x : I → ℤ) :
    rvalue (pullReal e f) x = rvalue f (coords e x) := by
  apply congrArg (f.1 + ·)
  apply Fintype.sum_equiv e
  intro i
  simp [pullReal, coords]

end RealRows

open RealRows

/-- Preserve the sign tests for every row at every integer site of the given lines. -/
theorem transfer {I A K : Type} [Fintype I] [Fintype A] (f : K → RForm I)
    (p v : A → I → ℤ) :
    ∃ g : K → Form I, ∀ i a (z : ℤ),
      (0 ≤ rvalue (f i) (p a + z • v a) ↔ 0 ≤ value (g i) (p a + z • v a)) := by
  choose G hG using fun i =>
    rational_lines (fun a => rvalue (f i) (p a)) (fun a => slope (f i) (v a))
  refine ⟨fun i => RealRows.convert (G i) (f i), fun i a z => ?_⟩
  rw [evaluate, line]
  exact hG i a z

theorem relax {I : Type} [Fintype I] {S : Set (I → ℤ)} {k : ℕ}
    (h : atMost S k) : rAtMost S k := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => toReal (f i), fun x => ?_⟩
  simp only [toReal_eval, Rat.cast_nonneg]
  exact hf x

theorem same_real {I I' A A' : Type} [Fintype I] [Fintype I'] (g : A ≃ A')
    (e : I ≃ I') (x : A → I → ℤ) (k : ℕ) :
    rAtMost (Set.range (fun i => coords e (x (g.symm i)))) k ↔
      rAtMost (Set.range x) k := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => pullReal e (f i), fun z => ?_⟩
    simp only [pullReal_value, hf (coords e z), coords_mem]
  · rintro ⟨f, hf⟩
    refine ⟨fun i => pullReal e.symm (f i), fun z => ?_⟩
    have h := (hf (coords e.symm z)).trans (coords_mem g e x _).symm
    simpa only [pullReal_value, coords_rev] using h

end Q21
