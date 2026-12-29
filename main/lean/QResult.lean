import QJournal
import QComplete
import QHeight
import QFiniteCost

/-! Adjacent exact costs over both fields. The same family witnesses the
failure of every computable bound on the integral representative height. -/
namespace Q21

variable {I : Type} [Fintype I]

/-- Finiteness of the minimum, independently of a reduction. -/
theorem unique_cost {S : Set (I → ℤ)} (fin : S.Finite) (h : closedHull S) :
    ∃! r, isRC S r := by
  classical
  have ex := finite_cost fin h
  have spec : isRC S (Nat.find ex) := ⟨Nat.find_spec ex,fun _ h' => Nat.find_min' ex h'⟩
  exact ⟨_,spec,fun _ h' => isRC.unique h' spec⟩

def isRealRC (S : Set (I → ℤ)) (r : ℕ) : Prop :=
  rAtMost S r ∧ ∀ t : ℕ, rAtMost S t → r ≤ t

def Both (S : Set (I → ℤ)) (r : ℕ) : Prop := isRC S r ∧ isRealRC S r

theorem both_of_minimum {S : Set (I → ℤ)} {k : ℕ} (upper : atMost S k)
    (lower : ∀ t, rAtMost S t → k ≤ t) : Both S k :=
  ⟨⟨upper,fun t h => lower t (relax h)⟩,relax upper,lower⟩

theorem sharp_values {A : Type} {x : ℕ → A → I → ℤ} {k : ℕ} {P : ℕ → Prop}
    (h : Sharp P k x) (n : ℕ) :
    (P n → Both (Set.range (x n)) k) ∧
    (¬ P n → Both (Set.range (x n)) (k+1)) := by
  obtain ⟨lo,mid,hi⟩ := h.2.2.2 n
  refine ⟨fun p => both_of_minimum ((h.1.2.2 n).2.2.mpr p) lo,?_⟩
  intro np
  refine both_of_minimum hi (fun t ht => ?_)
  have le := lo t ht
  exact lt_of_le_of_ne le (fun e => np (mid.mp (e.symm ▸ ht)))

theorem same_minima {A : Type} {x : ℕ → A → I → ℤ} {k : ℕ} {P : ℕ → Prop}
    (h : Sharp P k x) (n r : ℕ) :
    isRealRC (Set.range (x n)) r ↔ isRC (Set.range (x n)) r := by
  have ex : ∃ t, Both (Set.range (x n)) t := by
    by_cases hP : P n
    · exact ⟨k,(sharp_values h n).1 hP⟩
    · exact ⟨k+1,(sharp_values h n).2 hP⟩
  obtain ⟨t,hq,hr⟩ := ex
  constructor
  · intro s
    have e := le_antisymm (hr.2 _ s.1) (s.2 _ hr.1)
    exact e ▸ hq
  · intro s
    exact (isRC.unique hq s) ▸ hr

def CompleteRE (p : ℕ → Prop) : Prop :=
  REPred p ∧ (¬ ComputablePred p) ∧ (¬ REPred (fun n => ¬ p n)) ∧
    ∀ q : ℕ → Prop, REPred q → ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, p (f n) ↔ q n

/-- The oracle would only be required to halt on the displayed family.
The number of rows and the size of the point list are fixed before n. -/
theorem endpoint :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (k N : ℕ) (x : ℕ → Table d N), Primrec x ∧ Opposite x ∧
      (∀ n, admissible (x n)) ∧ (∃ a : ℕ, k = 2 ^ (a+1)) ∧
      (∃ i, ∀ n, (fun z => z i) '' Set.range (x n) = ({0,1} : Set ℤ)) ∧
      CompleteRE (fun n => atMost (Set.range (x n)) k) ∧
      (∀ n, let S := Set.range (x n)
            (atMost S k → Both S k) ∧ (¬ atMost S k → Both S (k+1))) ∧
      (¬ ∃ A : Table d N →. ℕ, Partrec A ∧ ∀ n, ∃ r ∈ A (x n), isRC (Set.range (x n)) r) ∧
      (¬ ∃ A : Table d N →. ℕ, Partrec A ∧ ∀ n, ∃ r ∈ A (x n), isRealRC (Set.range (x n)) r) ∧
      (¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, atMost (Set.range (x n)) k →
        ∃ F : IntegralRows d k, withinHeight (B n) F ∧ exactIntegral (Set.range (x n)) F) := by
  obtain ⟨P,hP,bad,neg,red⟩ := SwitchLogic.complete_set_primrec
  obtain ⟨d₀,h₀,dim⟩ := universal_sharp P hP
  refine ⟨d₀,h₀,fun d hd => ?_⟩
  obtain ⟨k,N,x,h⟩ := dim d hd
  obtain ⟨pr,opp,valid,eq⟩ := family_inputs h.1
  obtain ⟨i,bin⟩ := h.2.2.1
  have hard : CompleteRE (fun n => atMost (Set.range (x n)) k) := by
    rw [eq]
    exact ⟨hP,bad,neg,red⟩
  have alg := no_program pr hard.2.1
  refine ⟨k,N,x,pr,opp,valid,h.2.1,⟨i,fun n => binary_image (h.1.2.2 n).1 i (bin n)⟩,
    hard,?_,alg,?_,unbounded_height pr hard.2.2.1⟩
  · intro n
    have answers := sharp_values h n
    exact ⟨fun u => answers.1 ((h.1.2.2 n).2.2.mp u),
      fun u => answers.2 (mt (h.1.2.2 n).2.2.mpr u)⟩
  · rintro ⟨A,hA,ok⟩
    apply alg
    refine ⟨A,hA,fun n => ?_⟩
    obtain ⟨r,hr,cost⟩ := ok n
    exact ⟨r,hr,(same_minima h n r).mp cost⟩

end Q21
