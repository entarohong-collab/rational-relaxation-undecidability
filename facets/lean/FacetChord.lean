import FacetRegion

/-! A proper face must be contained in a tight row of any finite description. -/
namespace Q21.Polyhedron

variable {d k : ℕ} (s : Fin k → Form d)

/-- From a point with strictly positive slacks one can continue a little
further along any chord ending at that point. -/
lemma extend {x y : Point d} (hx : ∀ i, 0 < s i x) (hy : y ∈ region s) :
    ∃ z ∈ region s, x ∈ openSegment ℝ y z := by
  have short : ∀ I : Finset (Fin k),
      ∃ t : ℝ, 0 < t ∧ ∀ i ∈ I, t * s i y ≤ s i x := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i I _ ih =>
      obtain ⟨t,ht,hold⟩ := ih
      have hi : 0 < s i y + 1 := add_pos_of_nonneg_of_pos (hy i) one_pos
      let b := s i x / (s i y + 1)
      have hb : 0 < b := div_pos (hx i) hi
      refine ⟨min t b,lt_min ht hb,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hm
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ b) (hy _)).trans
          ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hb.le).trans
            (le_of_eq (div_mul_cancel₀ _ hi.ne')))
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ b) (hy _)).trans (hold j hm)
  obtain ⟨t,ht,hb⟩ := short Finset.univ
  have hsum : 0 < 1 + t := add_pos one_pos ht
  refine ⟨(-t) • y + (1+t) • x,?_,t / (1+t),1 / (1+t),
    div_pos ht hsum,div_pos one_pos hsum,?_,?_⟩
  · intro i
    rw [mix _ y x (show -t + (1+t) = 1 by ring)]
    linarith only [hb i (Finset.mem_univ i),mul_pos ht (hx i)]
  · rw [← add_div,add_comm t 1,div_self hsum.ne']
  · funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hsum.ne']
    ring

lemma face_in_row {F : Set (Point d)} (hF : Proper (region s) F) :
    ∃ i, F ⊆ active s i := by
  obtain ⟨ne,conv,ext,proper⟩ := hF
  by_contra no
  have every (i : Fin k) : ∃ x ∈ F, 0 < s i x := by
    by_contra! h
    exact no ⟨i,fun x hx => ⟨ext.subset hx,(h x hx).antisymm (ext.subset hx i)⟩⟩
  obtain ⟨x,hx,strict⟩ := simultaneous s ne conv ext.subset every
  apply proper
  intro y hy
  obtain ⟨z,hz,seg⟩ := extend s strict hy
  exact ext.left_mem_of_mem_openSegment hy hz hx seg

lemma tight_convex (i : Fin k) : Convex ℝ (active s i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨feasible s hx.1 hy.1 ha hb hab,?_⟩
  rw [mix _ x y hab,hx.2,hy.2,mul_zero,mul_zero,add_zero]

lemma tight_extreme (i : Fin k) : IsExtreme ℝ (region s) (active s i) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro x hx y hy z hz seg
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := seg
  have eq := hz.2
  rw [mix _ x y hab] at eq
  refine ⟨hx,le_antisymm ?_ (hx i)⟩
  by_contra! h
  exact (add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le (hy i))).ne' eq

end Q21.Polyhedron
