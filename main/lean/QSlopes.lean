import QResult

/-! Integral representatives, their normal vectors and computable input lengths. -/
namespace Q21

variable {d N k : ℕ}

/-- The same positive integer clears all constants and slopes in all rows. -/
theorem clear_rows (f : Fin k → Form (Fin d)) :
    ∃ (m : ℕ) (F : IntegralRows d k), 0 < m ∧
      ∀ i z, (integralValue F i z : ℚ) = (m : ℚ) * value (f i) z := by
  let a (r : Fin k × Option (Fin d)) := r.2.elim (f r.1).1 (f r.1).2
  let m := ∏ r, (a r).den
  have hm : 0 < m := Finset.prod_pos (fun r _ => Rat.den_pos (a r))
  have clear (r) : ∃ t : ℤ, (t : ℚ) = (m : ℚ) * a r := by
    have dvd : (a r).den ∣ m :=
      Finset.dvd_prod_of_mem (fun s => (a s).den) (Finset.mem_univ r)
    obtain ⟨b,hb⟩ := dvd
    refine ⟨(a r).num * (b : ℤ), ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, hb, Nat.cast_mul, mul_comm _ (a r),
      ← mul_assoc, Rat.mul_den_eq_num]
  choose F hF using clear
  refine ⟨m,F,hm,fun i z => ?_⟩
  have hb : (F (i,none) : ℚ) = (m : ℚ) * (f i).1 := hF _
  have hv (j : Fin d) : (F (i,some j) : ℚ) = (m : ℚ) * (f i).2 j := hF _
  simp only [integralValue,value,Int.cast_add,Int.cast_sum,Int.cast_mul,hb,hv,
    mul_add,Finset.mul_sum,mul_assoc]

theorem atMost_iff_integral (S : Set (Fin d → ℤ)) (k : ℕ) :
    atMost S k ↔ ∃ F : IntegralRows d k, exactIntegral S F := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨m,F,hm,hF⟩ := clear_rows f
    refine ⟨F,fun z => ?_⟩
    rw [← h z]
    apply forall_congr'
    intro i
    have e : 0 ≤ (integralValue F i z : ℚ) ↔ 0 ≤ value (f i) z := by
      rw [hF,mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr hm)]
    simpa using e
  · exact fun ⟨_,h⟩ => h.atMost

/-- The coordinate none is deliberately unrestricted. -/
def withinSlopes (H : ℕ) (F : IntegralRows d k) : Prop :=
  ∀ i j, |F (i,some j)| ≤ (H : ℤ)

namespace Height

/-- The largest absolute entry, with value zero for an empty table. -/
def radius (x : Table d N) : ℕ :=
  Finset.univ.sup fun r : Fin N × Fin d => (x r.1 r.2).natAbs

private theorem prim_sup {ι : Type} (s : Finset ι) (f : ℕ → ι → ℕ)
    (h : ∀ i, Primrec fun n => f n i) : Primrec fun n => s.sup (f n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Primrec.const 0).of_eq (by simp)
  | @insert i s _ ih =>
    apply (Primrec.ite (Primrec.nat_le.comp (h i) ih) ih (h i)).of_eq
    intro n
    rw [Finset.sup_insert]
    exact (max_def _ _).symm

theorem radius_prim {x : ℕ → Table d N} (input : Primrec x) :
    Primrec fun n => radius (x n) := by
  apply prim_sup Finset.univ (fun n (r : Fin N × Fin d) => (x n r.1 r.2).natAbs)
  exact fun r => Primrec.int_natAbs.comp (Primrec.fin_app.comp
    (Primrec.fin_app.comp input (Primrec.const r.1)) (Primrec.const r.2))

private theorem has_point (x : Table d N) (valid : admissible x) : Nonempty (Fin N) := by
  by_contra hn
  have e : Set.range x = ∅ := Set.eq_empty_of_forall_notMem
    (fun _ ⟨i,_⟩ => hn ⟨i⟩)
  have h := valid.2.2.1
  rw [e,Set.image_empty] at h
  simp at h

end Height

/-- Set each constant to minus the minimum of its linear part on the input.
All slopes are unchanged and the integer trace is preserved. -/
theorem tighten_slopes (x : Table d N) (ne : Nonempty (Fin N)) {H : ℕ}
    {F : IntegralRows d k} (hs : withinSlopes H F) (he : exactIntegral (Set.range x) F) :
    ∃ G : IntegralRows d k, (∀ i j, G (i,some j) = F (i,some j)) ∧
      (∀ i, |G (i,none)| ≤ ((d * H * Height.radius x : ℕ) : ℤ)) ∧
      exactIntegral (Set.range x) G := by
  let lin (i : Fin k) (z : Fin d → ℤ) := ∑ j, F (i,some j) * z j
  have mins (i : Fin k) : ∃ a : Fin N, ∀ b, lin i (x a) ≤ lin i (x b) := by
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun b => lin i (x b))
      (show (Finset.univ : Finset (Fin N)).Nonempty from ⟨ne.some,Finset.mem_univ _⟩)
    exact ⟨a,fun b => ha b (Finset.mem_univ b)⟩
  choose a ha using mins
  let G : IntegralRows d k := fun r =>
    r.2.elim (-lin r.1 (x (a r.1))) (fun j => F (r.1,some j))
  refine ⟨G,fun _ _ => rfl, ?_, ?_⟩
  · intro i
    change |-lin i (x (a i))| ≤ _
    rw [abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have bound (j : Fin d) : |x (a i) j| ≤ (Height.radius x : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (Finset.le_sup
        (f := fun r : Fin N × Fin d => (x r.1 r.2).natAbs) (Finset.mem_univ (a i,j)))
    calc
      _ ≤ ∑ _j : Fin d, (H : ℤ) * (Height.radius x : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hs i j) (bound j) (abs_nonneg _) (Int.natCast_nonneg _)
      _ = _ := by simp [Finset.sum_const,mul_assoc]
  · intro z
    change (∀ i, 0 ≤ -lin i (x (a i)) + lin i z) ↔ z ∈ Set.range x
    constructor
    · intro hz
      apply (he z).mp
      intro i
      have h := (he (x (a i))).mpr (Set.mem_range_self _) i
      change 0 ≤ F (i,none) + lin i (x (a i)) at h
      change 0 ≤ F (i,none) + lin i z
      linarith only [h,hz i]
    · rintro ⟨b,rfl⟩ i
      linarith only [ha i b]

/-- Even a bound on the integral slopes of one exact representative is impossible. -/
theorem unbounded_slopes {d N k : ℕ} {x : ℕ → Table d N} (input : Primrec x)
    (valid : ∀ n, admissible (x n)) (neg : ¬ REPred (fun n => ¬ atMost (Set.range (x n)) k)) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, atMost (Set.range (x n)) k →
      ∃ F : IntegralRows d k, withinSlopes (B n) F ∧ exactIntegral (Set.range (x n)) F := by
  rintro ⟨B,hB,h⟩
  apply unbounded_height input neg
  have mul (u v : ℕ → ℕ) (hu : Computable u) (hv : Computable v) :
      Computable (fun n => u n * v n) := Primrec.nat_mul.to_comp.comp hu hv
  have hc := mul _ _ (mul _ _ (Computable.const d) hB) (Height.radius_prim input).to_comp
  refine ⟨fun n => B n + d * B n * Height.radius (x n),
    Primrec.nat_add.to_comp.comp hB hc, fun n hn => ?_⟩
  obtain ⟨F,hs,he⟩ := h n hn
  obtain ⟨G,hG,hcst,exactG⟩ := tighten_slopes _ (Height.has_point _ (valid n)) hs he
  refine ⟨G, ?_,exactG⟩
  rintro ⟨i,_|j⟩
  · exact (hcst i).trans (Int.ofNat_le.mpr (Nat.le_add_left _ _))
  · rw [hG]
    exact (hs i j).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))

theorem unbounded_height_length {d N k : ℕ} {x : ℕ → Table d N} (input : Primrec x)
    (neg : ¬ REPred (fun n => ¬ atMost (Set.range (x n)) k))
    (length : Table d N → ℕ) (hl : Computable length) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, atMost (Set.range (x n)) k →
      ∃ F : IntegralRows d k, withinHeight (B (length (x n))) F ∧
        exactIntegral (Set.range (x n)) F := by
  rintro ⟨B,hB,h⟩
  exact unbounded_height input neg ⟨_,hB.comp (hl.comp input.to_comp),h⟩

theorem unbounded_slopes_length {d N k : ℕ} {x : ℕ → Table d N} (input : Primrec x)
    (valid : ∀ n, admissible (x n)) (neg : ¬ REPred (fun n => ¬ atMost (Set.range (x n)) k))
    (length : Table d N → ℕ) (hl : Computable length) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, atMost (Set.range (x n)) k →
      ∃ F : IntegralRows d k, withinSlopes (B (length (x n))) F ∧
        exactIntegral (Set.range (x n)) F := by
  rintro ⟨B,hB,h⟩
  exact unbounded_slopes input valid neg ⟨_,hB.comp (hl.comp input.to_comp),h⟩

end Q21
