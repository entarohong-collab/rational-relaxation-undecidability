import FacetMinimum

/-! Minimizing over all rational relaxations of a fixed table. -/
namespace Q21.Polyhedron

variable {d N : ℕ} (x : Fin N → Fin d → ℤ)

def rowCosts : Set ℕ :=
  { k | ∃ (A : Fin k → Fin d → ℚ) (b : Fin k → ℚ),
      ∀ z : Fin d → ℤ, z ∈ Set.range x ↔ ∀ i, (∑ j, A i j * (z j : ℚ)) ≤ b i }

def exactOn (P : Set (Point d)) : Prop :=
  ∀ z : Fin d → ℤ, (fun j => (z j : ℝ)) ∈ P ↔ z ∈ Set.range x

def rational (P : Set (Point d)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ),
    P = { y | ∀ i, (∑ j, (A i j : ℝ) * y j) ≤ (b i : ℝ) }

def facetCosts : Set ℕ :=
  { k | ∃ P : Set (Point d), rational P ∧ exactOn x P ∧ (facets P).ncard = k }

lemma rational_iff (P : Set (Point d)) : rational P ↔ ∃ m, Describes P m := by
  constructor
  · rintro ⟨m,A,b,rfl⟩
    exact ⟨m,A,b,Set.ext fun p => mem_iff A b p⟩
  · rintro ⟨m,A,b,rfl⟩
    exact ⟨m,A,b,Set.ext fun p => mem_iff A b p⟩

lemma relaxation_span (span : affineSpan ℝ (Set.range (fun i j => (x i j : ℝ))) = ⊤)
    {P : Set (Point d)} (ok : exactOn x P) : affineSpan ℝ P = ⊤ := by
  have sub : Set.range (fun i j => (x i j : ℝ)) ⊆ P := by
    rintro _ ⟨i,rfl⟩
    exact (ok (x i)).mpr (Set.mem_range_self i)
  exact top_unique (span ▸ affineSpan_mono ℝ sub)

lemma realized {k : ℕ} :
    k ∈ rowCosts x ↔ ∃ P, Describes P k ∧ exactOn x P := by
  constructor
  · rintro ⟨A,b,h⟩
    exact ⟨_,⟨A,b,rfl⟩,fun z => (lattice_iff A b z).trans (h z).symm⟩
  · rintro ⟨_,⟨A,b,rfl⟩,h⟩
    exact ⟨A,b,fun z => (h z).symm.trans (lattice_iff A b z)⟩

variable (span : affineSpan ℝ (Set.range (fun i j => (x i j : ℝ))) = ⊤)
include span

/-- This also excludes an infinite set being counted as zero by Set.ncard. -/
theorem finite_facets {P : Set (Point d)} (rat : rational P) (ok : exactOn x P) :
    (facets P).Finite :=
  (minimum_rows (relaxation_span x span ok) ((rational_iff P).mp rat)).1

theorem facets_to_rows : facetCosts x ⊆ rowCosts x := by
  rintro _ ⟨P,rat,ok,rfl⟩
  obtain ⟨_,h,_⟩ := minimum_rows (relaxation_span x span ok) ((rational_iff P).mp rat)
  exact (realized x).mpr ⟨P,h,ok⟩

theorem rows_to_facets {k : ℕ} (hk : k ∈ rowCosts x) :
    ∃ f ∈ facetCosts x, f ≤ k := by
  obtain ⟨P,hp,ok⟩ := (realized x).mp hk
  have rat : ∃ n, Describes P n := ⟨k,hp⟩
  obtain ⟨_,_,bound⟩ := minimum_rows (relaxation_span x span ok) rat
  exact ⟨_,⟨P,(rational_iff P).mpr rat,ok,rfl⟩,bound hp⟩

/-- The same least number, with the same original integer solution set. -/
theorem cost_iff (r : ℕ) : IsLeast (facetCosts x) r ↔ IsLeast (rowCosts x) r := by
  constructor
  · intro h
    refine ⟨facets_to_rows x span h.1,?_⟩
    intro k hk
    obtain ⟨f,hf,le⟩ := rows_to_facets x span hk
    exact (h.2 hf).trans le
  · intro h
    obtain ⟨f,hf,le⟩ := rows_to_facets x span h.1
    have eq : r = f := (h.2 (facets_to_rows x span hf)).antisymm le
    exact ⟨eq.symm ▸ hf,fun _ hg => h.2 (facets_to_rows x span hg)⟩

end Q21.Polyhedron
