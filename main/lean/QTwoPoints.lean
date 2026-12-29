import QSlopes

/-! The fixed background, the two points and the common direction can
be recovered explicitly from the ordered table in the reduction. -/
namespace Q21

variable {d N k : ℕ} {x : ℕ → Table d N}

def Motion (x : ℕ → Table d N) : Prop :=
  ∃ (S : Set (Fin d → ℤ)) (u v : Fin d → ℤ) (j : Fin d), S.Finite ∧
    ∀ n : ℕ, Set.range (x n) =
      S ∪ {u + Pi.single j (n : ℤ), v - Pi.single j (n : ℤ)}

theorem two_points (h : Opposite x) : Motion x := by
  classical
  obtain ⟨a,b,o,hab,m⟩ := h
  let I : Set (Fin N) := {i | i ≠ a ∧ i ≠ b}
  refine ⟨x 0 '' I, x 0 b, x 0 a, o, (Set.toFinite I).image _, fun n => ?_⟩
  have plus : x n b = x 0 b + Pi.single o (n : ℤ) := by
    funext j
    rw [m n b j]
    by_cases e : j = o <;> simp [step,Ne.symm hab,e]
  have minus : x n a = x 0 a - Pi.single o (n : ℤ) := by
    funext j
    rw [m n a j]
    by_cases e : j = o <;> simp [step,e,sub_eq_add_neg]
  have stay (i : Fin N) (e : i ∈ I) : x n i = x 0 i := by
    change i ≠ a ∧ i ≠ b at e
    funext j
    simp [m n i j,step,e.1,e.2]
  rw [← plus, ← minus]
  ext y
  simp only [Set.mem_range,Set.mem_union,Set.mem_image,Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases ha : i = a
    · exact .inr (.inr (congrArg (x n) ha))
    by_cases hb : i = b
    · exact .inr (.inl (congrArg (x n) hb))
    exact .inl ⟨i,⟨ha,hb⟩,(stay i ⟨ha,hb⟩).symm⟩
  · rintro (⟨i,e,rfl⟩|rfl|rfl)
    · exact ⟨i,stay i e⟩
    · exact ⟨b,rfl⟩
    · exact ⟨a,rfl⟩

/-- Both impossibility statements concern successful descriptions at budget k.
The outer function must be total, including on negative instances. -/
def NoCutoffs (x : ℕ → Table d N) (k : ℕ) : Prop :=
  (¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, atMost (Set.range (x n)) k →
    ∃ F : IntegralRows d k, withinHeight (B n) F ∧ exactIntegral (Set.range (x n)) F) ∧
  (¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, atMost (Set.range (x n)) k →
    ∃ F : IntegralRows d k, withinSlopes (B n) F ∧ exactIntegral (Set.range (x n)) F) ∧
  ∀ length : Table d N → ℕ, Computable length →
    (¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, atMost (Set.range (x n)) k →
      ∃ F : IntegralRows d k, withinHeight (B (length (x n))) F ∧
        exactIntegral (Set.range (x n)) F) ∧
    (¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, atMost (Set.range (x n)) k →
      ∃ F : IntegralRows d k, withinSlopes (B (length (x n))) F ∧
        exactIntegral (Set.range (x n)) F)

theorem no_cutoffs (hx : Primrec x) (valid : ∀ n, admissible (x n))
    (neg : ¬ REPred (fun n => ¬ atMost (Set.range (x n)) k)) : NoCutoffs x k :=
  ⟨unbounded_height hx neg, unbounded_slopes hx valid neg, fun length hl =>
    ⟨unbounded_height_length hx neg length hl,
      unbounded_slopes_length hx valid neg length hl⟩⟩

/-- The same complete set works simultaneously for all sufficiently large
dimensions. The two coefficient fields have the same minimum on this family. -/
theorem fixed_family :
    ∃ H : ℕ → Prop, CompleteRE H ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (k N : ℕ) (x : ℕ → Table d N), Primrec x ∧ Motion x ∧ Opposite x ∧
      (∀ n, admissible (x n)) ∧ (∃ a : ℕ, k = 2^(a+1)) ∧
      (∃ i, ∀ n, (fun z => z i) '' Set.range (x n) = ({0,1} : Set ℤ)) ∧
      (∀ n, (H n → Both (Set.range (x n)) k) ∧
        (¬ H n → Both (Set.range (x n)) (k+1))) ∧
      (¬ ∃ A : Table d N →. ℕ, Partrec A ∧ ∀ n, ∃ r ∈ A (x n), isRC (Set.range (x n)) r) ∧
      (¬ ∃ A : Table d N →. ℕ, Partrec A ∧ ∀ n, ∃ r ∈ A (x n), isRealRC (Set.range (x n)) r) ∧
      NoCutoffs x k := by
  obtain ⟨P,hP,bad,neg,red⟩ := SwitchLogic.complete_set_primrec
  obtain ⟨d₀,h₀,dim⟩ := universal_sharp P hP
  refine ⟨P,⟨hP,bad,neg,red⟩,d₀,h₀,fun d hd => ?_⟩
  obtain ⟨k,N,x,h⟩ := dim d hd
  obtain ⟨pr,opp,valid,eq⟩ := family_inputs h.1
  obtain ⟨i,bin⟩ := h.2.2.1
  rw [← eq] at bad neg
  have alg := no_program pr bad
  refine ⟨k,N,x,pr,two_points opp,opp,valid,h.2.1,
    ⟨i,fun n => binary_image (h.1.2.2 n).1 i (bin n)⟩,sharp_values h,alg,?_,
      no_cutoffs pr valid neg⟩
  rintro ⟨A,hA,ok⟩
  apply alg
  refine ⟨A,hA,fun n => ?_⟩
  obtain ⟨r,hr,cost⟩ := ok n
  exact ⟨r,hr,(same_minima h n r).mp cost⟩

end Q21
