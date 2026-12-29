import QAnswer

/-! Direct matrix formulation of the question. The last statement uses only
library notions. In particular it imposes no prescribed roles on the rows. -/
namespace Q21

theorem threshold_matrix {d : ℕ} (S : Set (Fin d → ℤ)) (k : ℕ) :
    atMost S k ↔
      ∃ (A : Fin k → Fin d → ℚ) (b : Fin k → ℚ),
        ∀ z : Fin d → ℤ, z ∈ S ↔ ∀ i, (∑ j, A i j * (z j : ℚ)) ≤ b i := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun i j => -(f i).2 j,fun i => (f i).1,fun z => ?_⟩
    rw [← hf z]
    apply forall_congr'
    intro i
    simp only [value,neg_mul,Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  · rintro ⟨A,b,ok⟩
    refine ⟨fun i => (b i,fun j => -A i j),fun z => ?_⟩
    rw [ok z]
    apply forall_congr'
    intro i
    simp only [value,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg,sub_nonneg]

/-- In each sufficiently large dimension there is a fixed list length for
which no partial recursive procedure returns the least rational row count
on all valid inputs. The entries of its input are integers, without annotations. -/
theorem journal :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ,
    ¬ ∃ F : (Fin N → Fin d → ℤ) →. ℕ, Partrec F ∧
      ∀ x : Fin N → Fin d → ℤ, Function.Injective x →
        affineSpan ℝ (Set.range (fun i j => (x i j : ℝ))) = ⊤ →
        (∀ z : Fin d → ℤ,
          (fun j => (z j : ℝ)) ∈ convexHull ℝ (Set.range (fun i j => (x i j : ℝ)))
            ↔ z ∈ Set.range x) →
        ∃ r ∈ F x, IsLeast { k : ℕ |
          ∃ (A : Fin k → Fin d → ℚ) (b : Fin k → ℚ),
            ∀ z : Fin d → ℤ, z ∈ Set.range x ↔
              ∀ i, (∑ j, A i j * (z j : ℚ)) ≤ b i } r := by
  obtain ⟨d₀,h₀,h⟩ := undecidable
  refine ⟨d₀,h₀,fun d hd => ?_⟩
  obtain ⟨_,N,_,_,_,_,_,_,_,no⟩ := h d hd
  refine ⟨N,?_⟩
  rintro ⟨F,comp,ans⟩
  apply no
  refine ⟨F,comp,fun x valid => ?_⟩
  have im : lift '' Set.range x = Set.range (fun i j => (x i j : ℝ)) := by
    ext z
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨x i,⟨i,rfl⟩,rfl⟩
  obtain ⟨inj,_,span,hull⟩ := valid
  rw [im] at span hull
  obtain ⟨r,mem,least⟩ := ans x inj span hull
  exact ⟨r,mem,(threshold_matrix _ _).mpr least.1,
    fun j t => least.2 ((threshold_matrix _ j).mp t)⟩

end Q21

