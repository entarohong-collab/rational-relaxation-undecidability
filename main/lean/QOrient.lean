import QPacket

/-! Orient a finite collection of tagged displacements using opposite rows. -/
namespace QPacket

variable {L W J : Type} [Fintype L] [Fintype W]

/-- A rational number strictly above a finite list, including the empty list. -/
private theorem above (s : Finset J) (v : J → ℚ) : ∃ c : ℚ, ∀ j ∈ s, v j < c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨c,hc⟩ := ih
    have e : max (v i) c < max (v i) c + 1 := lt_add_one _
    refine ⟨max (v i) c + 1, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact lt_of_le_of_lt (le_max_left _ _) e
    · exact lt_trans (hc j h) (lt_of_le_of_lt (le_max_right _ _) e)

/-- Keep both time coefficients fixed. On the chosen coordinate, every
previously satisfied test either stays constant or forbids just one value. -/
private theorem regular (D : Tests L W J)
    (tag : ∀ j, ∃ w, (D.shift j).w w = 1 ∨ (D.shift j).w w = -1)
    (s : Finset J) :
    ∃ u : W → ℚ, ∀ j ∈ s,
      dot (⟨fun _ => -1, fun _ => 2, u⟩ : Vec L W ℚ) (D.shift j) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨w,hw⟩ := tag i
    let p (j : J) := dot (⟨fun _ => -1, fun _ => 2, u⟩ : Vec L W ℚ) (D.shift j)
    let a (j : J) : ℚ := (D.shift j).w w
    obtain ⟨c,hc⟩ := above (insert i s) (fun j => -p j / a j)
    let u' (z : W) := u z + if z = w then c else 0
    refine ⟨u', fun j hj => ?_⟩
    have shift : dot (⟨fun _ => -1, fun _ => 2, u'⟩ : Vec L W ℚ) (D.shift j) =
        p j + c * a j := by
      simp [dot,p,a,u',add_mul,Finset.sum_add_distrib,ite_mul,add_assoc]
    rw [shift]
    by_cases ha : a j = 0
    · rcases Finset.mem_insert.mp hj with rfl | h
      · rcases hw with e | e <;> simp [a,e] at ha
      · rw [ha,mul_zero,add_zero]
        exact hu j h
    · intro hz
      have e : c = -p j / a j := (eq_div_iff ha).mpr (eq_neg_of_add_eq_zero_right hz)
      exact (hc j hj).ne e.symm

/-- The orientations may be chosen after all the displacements are given. -/
theorem orient [Fintype J] (D : Tests L W J)
    (tag : ∀ j, ∃ w, (D.shift j).w w = 1 ∨ (D.shift j).w w = -1) :
    ∃ b : J → Bool, Solvable (⟨b,D.shift⟩ : Tests L W J) := by
  obtain ⟨u,hu⟩ := regular D tag Finset.univ
  let f : Vec L W ℚ := ⟨fun _ => -1, fun _ => 2, u⟩
  let g : Vec L W ℚ := ⟨fun _ => 1, fun _ => -2, fun w => -u w⟩
  have opp (j : J) : dot g (D.shift j) = -dot f (D.shift j) := by
    simp [dot,g,f,neg_mul,Finset.sum_neg_distrib]
    ac_rfl
  refine ⟨fun j => decide (dot f (D.shift j) < 0), fun b => if b then g else f, ?_, ?_⟩
  · intro j
    change 0 < dot (if decide (dot f (D.shift j) < 0) then g else f) (D.shift j)
    have h : dot f (D.shift j) ≠ 0 := hu j (Finset.mem_univ _)
    rcases lt_or_gt_of_ne h with hn | hp
    · simp [hn,opp]
    · simpa [not_lt.mpr hp.le] using hp
  · intro _
    have basic : Window 0 1 2 := by
      rw [Window, Nat.cast_zero, zero_mul, zero_add, one_mul]
      exact ⟨lt_trans zero_lt_one one_lt_two, zero_lt_one, one_lt_two⟩
    refine ⟨0, ?_, ?_⟩ <;> simpa [f,g] using basic

end QPacket
