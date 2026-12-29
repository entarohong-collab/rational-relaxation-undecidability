import QOrdinaryWeight
import Mathlib.Algebra.Order.Ring.Abs

/-! Ordinary rows and rows that will later enforce the bounded projection. -/
namespace QChart
open QCube QPacket Hamming

variable {L W C J : Type} [Fintype L] [Fintype W] [Fintype C] [Fintype J]
    [DecidableEq L] [DecidableEq C]

private theorem response_bound (time amp : ℚ) (ha : 0 ≤ amp)
    (h : |time| ≤ amp) (z Q : ℤ) (hz : |z| ≤ Q) :
    -(amp * (Q : ℚ)) ≤ time * (z : ℚ) ∧ time * (z : ℚ) ≤ amp * (Q : ℚ) := by
  apply abs_le.mp
  rw [abs_mul]
  exact mul_le_mul h (by exact_mod_cast hz) (abs_nonneg _) ha

private def height (Q : ℤ) (amp : ℚ) : Mode L C J → ℚ :=
  Sum.elim (fun _ => amp * (Q : ℚ) + 1) (fun _ => 1)

private def weights (K T : ℚ) : Mode L C J → Bit C → ℚ :=
  Sum.elim (fun _ _ => K) (fun _ _ => T)

private theorem build_row (D : Tests L W J) (Q : ℤ) (hQ : 3 ≤ Q)
    (sw : L → Label C) (ax : Aux L C → Label C) (same : SameTail ax) (other : Other ax)
    (time : L → ℚ) (amp : ℚ) (ha : 0 ≤ amp) (hw : ∀ l, |time l| ≤ amp) :
    ∃ F, Valid D F ∧ Reject D Q F sw ax ∧ F.time = time ∧
      ∀ l b, nextTo b (sw l) → ∀ z : ℤ,
        score D F (.inl l) b false (Pi.single l z) = 2 * amp + time l * (z : ℚ) := by
  let K : ℚ := amp * (Q : ℚ) + 1 + 2 * amp
  have hq : 0 ≤ (Q : ℚ) := by exact_mod_cast (show (0 : ℤ) ≤ Q by omega)
  have hK : 0 ≤ K := by
    dsimp [K]
    linarith [mul_nonneg ha hq]
  let d : Mode L C J → ℚ := height Q amp
  let vec : Vec L W ℚ := ⟨fun l => coeff (sw l) (fun _ => K) (.inl false), time, 0⟩
  let pay (j : J) : ℚ := dot vec (D.shift j)
  let T : ℚ := K + 2 + ∑ j, |pay j|
  have hs : 0 ≤ ∑ j, |pay j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hT : K + 2 ≤ T := le_add_of_nonneg_right hs
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  let w : Mode L C J → Bit C → ℚ := weights K T
  let F := row D sw ax d w time 0
  have gated (l : L) (b : Cube C) (z : ℤ) :
      score D F (.inl l) b false (Pi.single l z) =
        dist (sw l) (fun _ => K) b - (amp * (Q : ℚ) + 1) + time l * (z : ℚ) := by
    unfold F
    rw [score_row, timer_one]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rfl
  have aux (m : (L × C) ⊕ J) (b : Cube C) (r : Bool) :
      score D F (.inr m) b r 0 =
        dist (ax (auxType D m)) (fun _ => T) b - 1 +
          (if r then extra D F (.inr m) else 0) := by
    unfold F
    rw [score_row, timer_zero, add_zero]
    rfl
  have paid (m : (L × C) ⊕ J) : 1 ≤ T + extra D F (.inr m) := by
    cases m with
    | inl a =>
      change 1 ≤ T + coeff (sw a.1) (fun _ => K) (.inr a.2)
      unfold coeff
      split <;> linarith
    | inr j =>
      change 1 ≤ T + pay j
      have h : |pay j| ≤ ∑ k, |pay k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (pay k)) (Finset.mem_univ j)
      unfold T
      linarith [neg_le_abs (pay j)]
  have legal (l : L) (b : Cube C) (hb : weight b % 2 = 0) (z : ℤ)
      (hz : |z| ≤ 2) : 0 ≤ score D F (.inl l) b false (Pi.single l z) := by
    rw [gated]
    have hi := dist_even (sw l) (fun _ => K) b hb K hK (fun _ => le_rfl)
    have ht := (response_bound _ _ ha (hw l) z 2 hz).1
    norm_num at ht
    dsimp [K] at hi
    linarith
  refine ⟨F, ⟨coherent_row D sw ax d w time 0 same (fun _ _ _ => rfl) (fun _ _ _ => rfl),
    ?_⟩, ⟨?_, ?_⟩, rfl, ?_⟩
  · intro m b r t hc hl
    rcases hl with ⟨rfl, hb, ht⟩ | ⟨rfl, rfl⟩
    · cases m with
      | inl l =>
        rcases ht with rfl | ⟨_, z, hz, rfl⟩
        · simpa using legal l b hb 0 (by decide)
        exact legal l b hb z hz
      | inr a =>
        have ht0 : t = 0 := ht.elim id False.elim
        rw [ht0, aux]
        have h := dist_even (ax (auxType D a)) (fun _ => T) b hb 1 zero_le_one
          (fun _ => hT1)
        simpa using sub_nonneg.mpr h
    · cases m with
      | inl l => exact False.elim (hc.resolve_left (by decide))
      | inr a =>
        have pick : ∃ s, b = peak s := by
          rcases hc with e | ha'
          · contradiction
          cases a with
          | inl h =>
            rcases ha' with h | h
            · exact ⟨false, h⟩
            · exact ⟨true, h⟩
          | inr j => exact ⟨true, ha'⟩
        obtain ⟨s, rfl⟩ := pick
        rw [aux]
        simp only [↓reduceIte]
        have h := dist_peak (ax (auxType D a)) (fun _ => T) s (other _) (fun _ => hT0) T
          (fun _ => le_rfl)
        linarith [paid a]
  · intro l z hz
    rw [gated, dist_self]
    linarith [(response_bound _ _ ha (hw l) _ _ hz).2]
  · intro m
    rw [aux, dist_self]
    norm_num
  · intro l b he z
    obtain ⟨i, hi⟩ := he
    rw [gated, dist_neighbor _ _ _ i hi]
    dsimp [K]
    ring

theorem build_ordinary (D : Tests L W J) (Q : ℤ) (hQ : 3 ≤ Q)
    (sw : L → Label C) (ax : Aux L C → Label C) (same : SameTail ax) (other : Other ax)
    (sg : L → Bool) : ∃ F, Ordinary D Q F sw ax sg := by
  let time (l : L) : ℚ := if sg l then -1 else 1
  have wt (l : L) : |time l| ≤ 1 := by unfold time; split <;> norm_num
  obtain ⟨F, h, rej, _, line⟩ := build_row D Q hQ sw ax same other time 1 zero_le_one wt
  refine ⟨F, h, rej, ?_⟩
  intro l b _ hn z hz
  rw [line l b hn z] at hz
  unfold time at hz
  split
  · next e =>
      rw [e] at hz
      exact_mod_cast (show (z : ℚ) ≤ 2 by norm_num at hz; linarith)
  · next e =>
      simp [e] at hz
      exact_mod_cast (show (-2 : ℚ) ≤ z by linarith)

theorem build_dormant (D : Tests L W J) (Q : ℤ) (hQ : 3 ≤ Q)
    (sw : L → Label C) (ax : Aux L C → Label C) (same : SameTail ax) (other : Other ax) :
    ∃ F, Dormant D Q F sw ax := by
  obtain ⟨F, h, rej, zero, _⟩ :=
    build_row D Q hQ sw ax same other 0 0 le_rfl (by simp)
  exact ⟨F, h, rej, zero⟩

end QChart
