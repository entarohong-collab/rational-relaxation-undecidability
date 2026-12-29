import FacetChord

/-! Only irredundancy and full affine span are needed for the row bijection. -/
namespace Q21.Polyhedron

variable {d k : ℕ} (s : Fin k → Form d)

/-- Each essential inequality has a point on its boundary on no other boundary. -/
lemma single_active (span : affineSpan ℝ (region s) = ⊤) (ess : Essential s)
    (i : Fin k) : ∃ z ∈ active s i, ∀ j, j ≠ i → 0 < s j z := by
  obtain ⟨x,_,hx⟩ := anchor s span ess
  obtain ⟨u,hu,other⟩ := ess i
  let D := -s i u + s i x
  have pos : 0 < D := add_pos (neg_pos.mpr hu) (hx i)
  let a := -s i u / D
  let b := s i x / D
  have ha : 0 < a := div_pos (neg_pos.mpr hu) pos
  have hb : 0 < b := div_pos (hx i) pos
  have hab : a + b = 1 := by
    rw [show a + b = D / D by exact (add_div _ _ _).symm,div_self pos.ne']
  let z := a • x + b • u
  have hit : s i z = 0 := by
    dsimp only [z]
    rw [mix _ x u hab]
    dsimp only [a,b]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    rw [show -s i u * s i x + s i x * s i u = 0 by ring,zero_div]
  have away (j : Fin k) (ne : j ≠ i) : 0 < s j z := by
    dsimp only [z]
    rw [mix _ x u hab]
    exact add_pos_of_pos_of_nonneg (mul_pos ha (hx j)) (mul_nonneg hb.le (other j ne))
  refine ⟨z,⟨?_,hit⟩,away⟩
  intro j
  by_cases eq : j = i
  · exact eq.symm ▸ hit.ge
  · exact (away j eq).le

lemma active_mem (span : affineSpan ℝ (region s) = ⊤) (ess : Essential s)
    (i : Fin k) : active s i ∈ facets (region s) := by
  obtain ⟨z,hz,unique⟩ := single_active s span ess i
  obtain ⟨x,hx,strict⟩ := anchor s span ess
  refine ⟨⟨⟨z,hz⟩,tight_convex s i,tight_extreme s i,?_⟩,?_⟩
  · intro h
    exact (strict i).ne' (h hx).2
  · intro G hG inc
    obtain ⟨j,hj⟩ := face_in_row s hG
    have eq : j = i := by
      by_contra h
      exact (unique j h).ne' (hj (inc hz)).2
    exact eq ▸ hj

theorem row_bijection (span : affineSpan ℝ (region s) = ⊤) (ess : Essential s) :
    Function.Injective (active s) ∧ Set.range (active s) = facets (region s) := by
  constructor
  · intro i j eq
    obtain ⟨z,hz,unique⟩ := single_active s span ess i
    rw [eq] at hz
    by_contra h
    exact (unique j (Ne.symm h)).ne' hz.2
  · ext F
    constructor
    · rintro ⟨i,rfl⟩
      exact active_mem s span ess i
    · intro h
      obtain ⟨i,hi⟩ := face_in_row s h.1
      exact ⟨i,Set.Subset.antisymm (h.2 _ (active_mem s span ess i).1 hi) hi⟩

theorem row_count (span : affineSpan ℝ (region s) = ⊤) (ess : Essential s) :
    (facets (region s)).Finite ∧ (facets (region s)).ncard = k := by
  obtain ⟨inj,eq⟩ := row_bijection s span ess
  rw [← eq,Set.ncard_range_of_injective inj,Nat.card_fin]
  exact ⟨Set.finite_range _,rfl⟩

end Q21.Polyhedron
