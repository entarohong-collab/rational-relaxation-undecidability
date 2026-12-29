import FacetCount

/-! Minimize the number of rational inequalities while keeping the entire
real set fixed, including the points outside the lattice. -/
namespace Q21.Polyhedron

variable {d k : ℕ}

noncomputable def evaluation (a : Fin d → ℚ) : Point d →ₗ[ℝ] ℝ where
  toFun x := ∑ j, (a j : ℝ) * x j
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable def rows (A : Fin k → Fin d → ℚ) (b : Fin k → ℚ) (i : Fin k) : Form d :=
  AffineMap.const ℝ (Point d) (b i : ℝ) - (evaluation (A i)).toAffineMap

lemma rows_apply (A : Fin k → Fin d → ℚ) (b : Fin k → ℚ) (i : Fin k) (x : Point d) :
    rows A b i x = (b i : ℝ) - ∑ j, (A i j : ℝ) * x j := rfl

def Describes (P : Set (Point d)) (k : ℕ) : Prop :=
  ∃ (A : Fin k → Fin d → ℚ) (b : Fin k → ℚ), region (rows A b) = P

lemma mem_iff (A : Fin k → Fin d → ℚ) (b : Fin k → ℚ) (x : Point d) :
    x ∈ region (rows A b) ↔ ∀ i, (∑ j, (A i j : ℝ) * x j) ≤ (b i : ℝ) := by
  change (∀ i, 0 ≤ rows A b i x) ↔ _
  simp only [rows_apply,sub_nonneg]

lemma lattice_iff (A : Fin k → Fin d → ℚ) (b : Fin k → ℚ) (z : Fin d → ℤ) :
    (fun j => (z j : ℝ)) ∈ region (rows A b) ↔
      ∀ i, (∑ j, A i j * (z j : ℚ)) ≤ b i := by
  rw [mem_iff]
  apply forall_congr'
  intro i
  rw [← Rat.cast_le (K := ℝ) (p := ∑ j, A i j * (z j : ℚ)) (q := b i)]
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]

lemma minimum_essential {A : Fin k → Fin d → ℚ} {b : Fin k → ℚ}
    (minimal : ∀ n, Describes (region (rows A b)) n → k ≤ n) :
    Essential (rows A b) := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ k =>
    intro i
    by_contra fail
    apply (Nat.not_succ_le_self k)
    apply minimal
    refine ⟨fun j => A (i.succAbove j),fun j => b (i.succAbove j),?_⟩
    ext x
    constructor
    · intro kept
      have good (j) (ne : j ≠ i) : 0 ≤ rows A b j x := by
        obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq ne
        exact kept u
      intro j
      by_cases eq : j = i
      · subst j
        exact le_of_not_gt fun h => fail ⟨x,h,good⟩
      · exact good j eq
    · intro full j
      exact full (i.succAbove j)

/-- For this fixed real polyhedron the minimum is attained, and equals the
cardinality of its intrinsic facet set. All descriptions remain rational. -/
theorem minimum_rows {P : Set (Point d)} (span : affineSpan ℝ P = ⊤)
    (has : ∃ k, Describes P k) :
    (facets P).Finite ∧ IsLeast {k | Describes P k} (facets P).ncard := by
  classical
  obtain ⟨A,b,e⟩ := Nat.find_spec has
  have least (n) (hn : Describes P n) : Nat.find has ≤ n := Nat.find_min' has hn
  have ess : Essential (rows A b) := minimum_essential (by rw [e]; exact least)
  obtain ⟨fin,card⟩ := row_count (rows A b) (by rw [e]; exact span) ess
  rw [e] at fin card
  rw [card]
  exact ⟨fin,Nat.find_spec has,fun {n} hn => least n hn⟩

end Q21.Polyhedron
