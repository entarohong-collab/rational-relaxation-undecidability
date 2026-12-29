import QPublication

/-! A direct reading of Theorem 1. The two matrix minima have no restrictions
on the rows. The same finite background and the same axis work at every index. -/
namespace Q21

variable {d N : ℕ}

theorem motion_size {x : ℕ → Table d N} {S : Set (Fin d → ℤ)} {u v : Fin d → ℤ}
    {j : Fin d} (fin : S.Finite) (inj : ∀ n, Function.Injective (x n))
    (move : ∀ n, Set.range (x n) =
      S ∪ {u + Pi.single j (n : ℤ), v - Pi.single j (n : ℤ)}) :
    ∀ n, (Set.range (x n)).ncard = S.ncard + 2 := by
  -- At a sufficiently large index the two coordinates straddle all of S.
  -- Injectivity keeps the cardinality constant even at smaller indices.
  obtain ⟨lo,hlo⟩ := (fin.image (fun z => z j)).bddBelow
  obtain ⟨hi,hhi⟩ := (fin.image (fun z => z j)).bddAbove
  let t := (hi - u j).toNat + (v j - lo).toNat + (v j - u j).toNat + 1
  let p := u + Pi.single j (t : ℤ)
  let q := v - Pi.single j (t : ℤ)
  have ep : p j = u j + (t : ℤ) := by simp [p]
  have eq : q j = v j - (t : ℤ) := by simp [q]
  have hp : p ∉ S := by
    intro h
    have g : p j ≤ hi := hhi (Set.mem_image_of_mem (fun z => z j) h)
    omega
  have hq : q ∉ S := by
    intro h
    have g : lo ≤ q j := hlo (Set.mem_image_of_mem (fun z => z j) h)
    omega
  have hpq : p ≠ q := by
    intro h
    have g : p j = q j := congrFun h j
    omega
  have sep : Disjoint S {p,q} := by
    apply Set.disjoint_left.mpr
    intro z hz h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact hp hz
    · exact hq hz
  intro n
  rw [Set.ncard_range_of_injective (inj n), ← Set.ncard_range_of_injective (inj t), move t]
  exact (Set.ncard_union_eq sep fin (Set.toFinite _)).trans
    (congrArg (S.ncard + ·) (Set.ncard_pair hpq))

theorem threshold_real_matrix (S : Set (Fin d → ℤ)) (k : ℕ) :
    rAtMost S k ↔
      ∃ (A : Fin k → Fin d → ℝ) (b : Fin k → ℝ),
        ∀ z : Fin d → ℤ, z ∈ S ↔ ∀ i, (∑ j, A i j * (z j : ℝ)) ≤ b i := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun i j => -(f i).2 j,fun i => (f i).1,fun z => ?_⟩
    rw [← hf z]
    apply forall_congr'
    intro i
    simp only [rvalue,neg_mul,Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  · rintro ⟨A,b,ok⟩
    refine ⟨fun i => (b i,fun j => -A i j),fun z => ?_⟩
    rw [ok z]
    apply forall_congr'
    intro i
    simp only [rvalue,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg,sub_nonneg]

/-- The two minimum row counts in the original coordinates. -/
def MatrixMinima (S : Set (Fin d → ℤ)) (r : ℕ) : Prop :=
  IsLeast {k : ℕ | ∃ (A : Fin k → Fin d → ℚ) (b : Fin k → ℚ),
    ∀ z : Fin d → ℤ, z ∈ S ↔ ∀ i, (∑ j, A i j * (z j : ℚ)) ≤ b i} r ∧
  IsLeast {k : ℕ | ∃ (A : Fin k → Fin d → ℝ) (b : Fin k → ℝ),
    ∀ z : Fin d → ℤ, z ∈ S ↔ ∀ i, (∑ j, A i j * (z j : ℝ)) ≤ b i} r

theorem matrix_minima_iff (S : Set (Fin d → ℤ)) (r : ℕ) :
    MatrixMinima S r ↔ Both S r := by
  unfold MatrixMinima
  simp only [← threshold_matrix S, ← threshold_real_matrix S]
  rfl

theorem theorem_one :
    ∃ H : ℕ → Prop, CompleteRE H ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (k N : ℕ) (x : ℕ → Table d N) (S : Set (Fin d → ℤ))
        (u v : Fin d → ℤ) (j : Fin d),
      Primrec x ∧ S.Finite ∧ (∃ a : ℕ, k = 2^(a+1)) ∧
      (∀ n, Set.range (x n) =
        S ∪ {u + Pi.single j (n : ℤ), v - Pi.single j (n : ℤ)}) ∧
      (∀ n, (Set.range (x n)).ncard = S.ncard + 2) ∧
      (∀ n, admissible (x n)) ∧
      (∃ i, ∀ n, (fun z => z i) '' Set.range (x n) = ({0,1} : Set ℤ)) ∧
      (∀ n, (H n → MatrixMinima (Set.range (x n)) k) ∧
        (¬ H n → MatrixMinima (Set.range (x n)) (k+1))) ∧
      (¬ ∃ A : Table d N →. ℕ, Partrec A ∧ ∀ n, ∃ r ∈ A (x n), MatrixMinima (Set.range (x n)) r) ∧
      NoCutoffs x k := by
  obtain ⟨H,complete,d₀,lb,all⟩ := fixed_family
  refine ⟨H,complete,d₀,lb,fun d hd => ?_⟩
  obtain ⟨k,N,x,pr,⟨S,u,v,j,fin,mv⟩,_,valid,pow,width,cost,no,_,cut⟩ := all d hd
  refine ⟨k,N,x,S,u,v,j,pr,fin,pow,mv,motion_size fin (fun n => (valid n).1) mv,
    valid,width,fun n => ?_,?_,cut⟩
  · exact ⟨fun h => (matrix_minima_iff _ _).mpr ((cost n).1 h),
           fun h => (matrix_minima_iff _ _).mpr ((cost n).2 h)⟩
  · rintro ⟨A,alg,answers⟩
    apply no
    refine ⟨A,alg,fun n => ?_⟩
    obtain ⟨r,mem,hr⟩ := answers n
    exact ⟨r,mem,((matrix_minima_iff _ _).mp hr).1⟩

end Q21
