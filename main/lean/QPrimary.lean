import QPrimaryRows

/-! One common integer bound for the two main rows in every comparison chart. -/
namespace QChart
open QCube QPacket PrimaryRows

variable {L W C J : Type} [Fintype L] [Fintype W] [Fintype C] [Fintype J]
    [DecidableEq L] (D : Tests L W J)

theorem build_primary (sol : Solvable D) :
    ∃ Q : ℤ, 3 ≤ Q ∧ ∃ P : Bool → Row L W C J, Primary D Q P := by
  classical
  obtain ⟨f,hf⟩ := sol
  obtain ⟨ρ,hp,ht,hd⟩ := choose_depth D f hf
  let g (s : Bool) (l : L) (b : Cube C) :=
    lin (bits ((f s).a l) (tail f s l) 0) b
  let v (i : Bool × L × Cube C) := g i.1 i.2.1 i.2.2 / |(f i.1).t i.2.1|
  obtain ⟨Q,hQ,hg⟩ := uniform v
  refine ⟨Q,hQ,main D f ρ,fun s => valid D f s hp ht hd,
    fun m s => owner D f s m hp,?_⟩
  intro l b z h
  have h₀ := h false
  have h₁ := h true
  rw [gate_score] at h₀ h₁
  obtain ⟨n,hn,hn'⟩ := hf.2 l
  have p := hn.1
  have p' := hn'.1
  have neg : (f true).t l < 0 := neg_pos.mp p'
  have avoid : ∀ s, b ≠ peak s := by
    rintro (_|_) rfl
    · rw [at_peak] at h₀ h₁
      simp only [Bool.false_eq_true,↓reduceIte] at h₀ h₁
      exact no_int hn hn' z (by linarith) (by linarith)
    · rw [at_peak] at h₀ h₁
      simp only [↓reduceIte,add_zero] at h₀ h₁
      exact no_int hn' hn (-z) (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨abs_le.mpr ⟨?_,?_⟩,avoid,?_⟩
  · have m : g false l b / |(f false).t l| ≤ Q := hg (false,l,b)
    rw [abs_of_pos p] at m
    have le := time_bound (a := g false l b) (z := -z) p (by unfold g; push_cast; linarith) m
    omega
  · have m : g true l b / |(f true).t l| ≤ Q := hg (true,l,b)
    rw [abs_of_neg neg] at m
    exact time_bound (a := g true l b) p' (by unfold g; linarith) m
  · intro hz
    have e := head_or_peak b hz avoid
    rw [head_only _ _ _ b hz e,zero_mul,zero_add] at h₀ h₁
    have eq : (z : ℚ) = 0 := by
      rcases lt_trichotomy (z:ℚ) 0 with lt|eq|gt
      · exact False.elim ((not_lt_of_ge h₀) (mul_neg_of_pos_of_neg p lt))
      · exact eq
      · exact False.elim ((not_lt_of_ge h₁) (mul_neg_of_neg_of_pos neg gt))
    exact_mod_cast eq

end QChart
