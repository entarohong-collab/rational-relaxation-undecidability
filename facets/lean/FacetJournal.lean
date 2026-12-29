import FacetCost
import QJournal

/-! A direct geometric statement of the obstruction in the published question. -/
namespace Q21

/-- Facets are the maximal nonempty proper faces of the real polyhedron.
The objective counts subsets, independently of the chosen defining rows. -/
theorem journal_facets :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ,
    ¬ ∃ F : (Fin N → Fin d → ℤ) →. ℕ, Partrec F ∧
      ∀ x : Fin N → Fin d → ℤ, Function.Injective x →
        affineSpan ℝ (Set.range (fun i j => (x i j : ℝ))) = ⊤ →
        (∀ z : Fin d → ℤ,
          (fun j => (z j : ℝ)) ∈ convexHull ℝ (Set.range (fun i j => (x i j : ℝ)))
            ↔ z ∈ Set.range x) →
        ∃ r ∈ F x, IsLeast { k : ℕ |
          ∃ P : Set (Fin d → ℝ),
            (∃ (m : ℕ) (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ),
              P = { y | ∀ i, (∑ j, (A i j : ℝ) * y j) ≤ (b i : ℝ) }) ∧
            (∀ z : Fin d → ℤ, (fun j => (z j : ℝ)) ∈ P ↔ z ∈ Set.range x) ∧
            { G : Set (Fin d → ℝ) |
              (G.Nonempty ∧ Convex ℝ G ∧ IsExtreme ℝ P G ∧ ¬ P ⊆ G) ∧
              ∀ H : Set (Fin d → ℝ),
                (H.Nonempty ∧ Convex ℝ H ∧ IsExtreme ℝ P H ∧ ¬ P ⊆ H) →
                G ⊆ H → H ⊆ G }.ncard = k } r := by
  obtain ⟨d₀,h₀,main⟩ := journal
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨N,obstruction⟩ := main d hd
  refine ⟨N,?_⟩
  rintro ⟨F,pc,ans⟩
  apply obstruction
  refine ⟨F,pc,?_⟩
  intro x inj span hull
  obtain ⟨r,mem,least⟩ := ans x inj span hull
  exact ⟨r,mem,(Polyhedron.cost_iff x span r).mp least⟩

end Q21
