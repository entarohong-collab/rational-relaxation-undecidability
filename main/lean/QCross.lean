import QCube
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Odd vertices assign the rows. A first exit determines an open interval. -/
namespace QCube

variable {C : Type} [Fintype C] [DecidableEq C]

private theorem odd_flip (o : Label C) (z : Bit C) : weight (flip o.val z) % 2 = 0 := by
  have h := o.property
  unfold weight at h ⊢
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at h ⊢
  have e : (∑ j ∈ Finset.univ.erase z, if flip o.val z j then 1 else 0 : ℕ) =
      ∑ j ∈ Finset.univ.erase z, if o.val j then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [flip, (Finset.mem_erase.mp hj).1]
  rw [e]
  cases hz : o.val z <;> simp [flip, hz] at h ⊢ <;> omega

private theorem flip_value (a : Bit C → ℚ) (b : Cube C) (z : Bit C) :
    lin a (flip b z) = lin a b + (if b z then -a z else a z) := by
  unfold lin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
      ← Finset.add_sum_erase Finset.univ (fun j => a j * val (b j)) (Finset.mem_univ z)]
  have e : (∑ j ∈ Finset.univ.erase z, a j * val (flip b z j)) =
      ∑ j ∈ Finset.univ.erase z, a j * val (b j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [flip, (Finset.mem_erase.mp hj).1]
  rw [e]
  cases hz : b z <;> simp [flip, hz, val] <;> ring

theorem side_unique {b c : Bool} {w : ℚ} (hb : posSide b w) (hc : posSide c w) :
    b = c := by
  cases b <;> cases c <;> simp [posSide] at hb hc ⊢ <;> linarith

/-- A row can exclude only the vertex determined by its coefficient signs. -/
theorem owners {I : Type} [Fintype I]
    (card : Fintype.card I = Fintype.card (Label C))
    (p : I → ℚ) (a : I → Bit C → ℚ)
    (keep : ∀ i b, weight b % 2 = 0 → 0 ≤ p i + lin (a i) b)
    (kill : ∀ o : Label C, ∃ i, p i + lin (a i) o.val < 0) :
    ∃ σ : I ≃ Label C, ∀ i, p i + lin (a i) (σ i).val < 0 ∧
      ∀ z, posSide ((σ i).val z) (a i z) := by
  choose f hf using kill
  have signs (o : Label C) (z : Bit C) : posSide (o.val z) (a (f o) z) := by
    have h := keep (f o) _ (odd_flip o z)
    rw [flip_value] at h
    unfold posSide
    cases e : o.val z <;> simp [e] at h ⊢ <;> linarith [hf o]
  have inj : Function.Injective f := by
    intro o r e
    apply Subtype.ext
    funext z
    have h := signs o z
    rw [e] at h
    exact side_unique h (signs r z)
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj,card.symm⟩)
  refine ⟨E.symm, ?_⟩
  intro i
  obtain ⟨o, rfl⟩ := E.surjective i
  rw [E.symm_apply_apply]
  exact ⟨hf o, signs o⟩

omit [DecidableEq C] in
theorem peak_odd (s : Bool) : weight (peak (C := C) s) % 2 = 1 := by
  unfold weight
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  cases s <;> simp [peak]

omit [DecidableEq C] in
theorem peak_of_zero (o : Label C) (h : zeroTail o.val) :
    o.val = peak false ∨ o.val = peak true := by
  have w := o.property
  unfold weight at w
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at w
  unfold zeroTail at h
  simp only [h, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero] at w
  have aux : o.val (.inl true) ≠ o.val (.inl false) := by
    intro he
    cases ht : o.val (.inl false) <;> simp [he, ht] at w
  suffices o.val = peak (o.val (.inl true)) by
    cases he : o.val (.inl true) <;> rw [he] at this
    · exact .inl this
    · exact .inr this
  funext z
  rcases z with b | j
  · cases b <;> cases ht : o.val (.inl true) <;> cases hf : o.val (.inl false) <;>
      simp [ht, hf, peak] at aux ⊢
  · exact h j

private theorem paired_flips (a : Bit C → ℚ) (b c : Cube C) (z : Bit C) (ne : b z ≠ c z) :
    lin a (flip b z) + lin a (flip c z) = lin a b + lin a c := by
  rw [flip_value, flip_value]
  cases hb : b z <;> cases hc : c z <;> simp [hb, hc] at ne ⊢ <;> ring

omit [Fintype C] in
private theorem flipped_tails (b c : Cube C) (z : Bit C) (ne : b z ≠ c z)
    (hb : zeroTail (flip b z)) (hc : zeroTail (flip c z)) : zeroTail b ∧ zeroTail c := by
  have n (j : C) : Sum.inr j ≠ z := by
    intro e
    subst z
    have h := hb j
    have g := hc j
    simp [flip] at h g
    exact ne (h.trans g.symm)
  exact ⟨fun j => by simpa [flip, n j] using hb j, fun j => by simpa [flip, n j] using hc j⟩

/-- At the first crossing the two compared times add up to one signed step.
A single thick even vertex would already contradict rejection of both points. -/
private theorem protection (a : Bit C → ℚ) (p v : ℚ)
    (keep : ∀ b, weight b % 2 = 0 → ∀ t : ℤ,
      (t = 0 ∨ (¬zeroTail b ∧ |t| ≤ 2)) → 0 ≤ p + lin a b + v * t)
    (b c : Label C) (ne : b ≠ c) (e : ℤ) (he : |e| ≤ 2)
    (cut : p + lin a b + (p + lin a c) + v * e < 0) :
    zeroTail b.val ∧ zeroTail c.val ∧ 0 ≤ p + lin a b + (p + lin a c) := by
  have diff : ∃ z, b.val z ≠ c.val z := by
    by_contra! h
    exact ne (Subtype.ext (funext h))
  obtain ⟨z,hz⟩ := diff
  have id := paired_flips a _ _ _ hz
  have k1 := keep _ (odd_flip b z)
  have k2 := keep _ (odd_flip c z)
  have k10 := k1 0 (.inl rfl)
  have k20 := k2 0 (.inl rfl)
  simp only [Int.cast_zero, mul_zero, add_zero] at k10 k20
  have h1 : zeroTail (flip b.val z) := by
    by_contra hh
    linarith only [cut,id,k20,k1 e (.inr ⟨hh,he⟩)]
  have h2 : zeroTail (flip c.val z) := by
    by_contra hh
    linarith only [cut,id,k10,k2 e (.inr ⟨hh,he⟩)]
  obtain ⟨b0,c0⟩ := flipped_tails _ _ _ hz h1 h2
  exact ⟨b0,c0,by linarith only [id,k10,k20]⟩

private theorem first_step {I : Type} (g v : I → ℚ) (neg : ∀ r, g r < 0)
    (live : ∃ i, v i ≠ 0) :
    ∃ n : ℕ, (∀ r, g r + v r * n < 0 ∧ g r - v r * n < 0) ∧
      ∃ r, 0 ≤ g r + v r * ((n:ℚ)+1) ∨ 0 ≤ g r - v r * ((n:ℚ)+1) := by
  classical
  have ex : ∃ n : ℕ, ∃ r, 0 ≤ g r + v r * ((n:ℚ)+1) ∨
                           0 ≤ g r - v r * ((n:ℚ)+1) := by
    obtain ⟨i,hi⟩ := live
    have pos := abs_pos.mpr hi
    obtain ⟨n,hn⟩ := exists_nat_gt (-g i / |v i|)
    have hh := (div_lt_iff₀ pos).mp hn
    rcases lt_or_gt_of_ne hi with h | h
    · rw [abs_of_neg h] at hh
      exact ⟨n,i,.inr (by linarith only [hh,h])⟩
    · rw [abs_of_pos h] at hh
      exact ⟨n,i,.inl (by linarith only [hh,h])⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  intro r
  cases hn : Nat.find ex with
  | zero => simp [neg]
  | succ m =>
    have h := Nat.find_min ex (m := m) (by omega)
    push Not at h
    simpa only [Nat.cast_succ] using h r

/-- The two slopes in the first bit and the time slopes determine one open window. -/
theorem crossing {I : Type} [Fintype I] (σ : I ≃ Label C) (p : I → ℚ)
    (a : I → Bit C → ℚ) (v : I → ℚ)
    (own : ∀ i, p i + lin (a i) (σ i).val < 0)
    (keep : ∀ i b, weight b % 2 = 0 → ∀ t : ℤ,
      (t = 0 ∨ (¬zeroTail b ∧ |t| ≤ 2)) → 0 ≤ p i + lin (a i) b + v i * t)
    (kill : ∀ (o : Label C) (t : ℤ), ∃ i, p i + lin (a i) o.val + v i * t < 0)
    (live : ∃ i, v i ≠ 0)
    (i j : I) (hi : (σ i).val = peak false) (hj : (σ j).val = peak true)
    (vi : 0 < v i) (vj : v j < 0) :
    ∃ n : ℕ, QPacket.Window n (-(a i (.inl false))) (v i) ∧
      QPacket.Window n (a j (.inl false)) (-(v j)) := by
  obtain ⟨n, before, r, out⟩ :=
    first_step (fun k => p k + lin (a k) (σ k).val) v own live
  have thin (k : I) (hk : zeroTail (σ k).val) : k = i ∨ k = j := by
    rcases peak_of_zero (σ k) hk with h | h
    · exact .inl (σ.injective (Subtype.ext (h.trans hi.symm)))
    · exact .inr (σ.injective (Subtype.ext (h.trans hj.symm)))
  have jump (k : I) (e : ℤ) (he : e = 1 ∨ e = -1)
      (exit : 0 ≤ p k + lin (a k) (σ k).val + v k * ((n:ℚ)+1) * e) :
      ∃ l, (k = i ∨ k = j) ∧ (l = i ∨ l = j) ∧
        p l + lin (a l) (σ k).val + v l * ((n:ℚ)+1) * e < 0 ∧
        0 ≤ p l + lin (a l) (σ l).val - v l * ((n:ℚ)+1) * e := by
    obtain ⟨l,hl⟩ := kill (σ k) (((n:ℤ)+1) * e)
    push_cast at hl
    rw [← mul_assoc] at hl
    have ne : σ l ≠ σ k := by
      intro eq
      have := σ.injective eq
      subst l
      exact not_lt.mpr exit hl
    have prev : p l + lin (a l) (σ l).val - v l * (n:ℚ) * e < 0 := by
      rcases he with rfl | rfl
      · simpa using (before l).2
      · simpa using (before l).1
    obtain ⟨ll,kk,h⟩ := protection (a l) (p l) (v l) (keep l) (σ l) (σ k)
      ne e (by rcases he with rfl | rfl <;> decide) (by linarith only [prev,hl])
    exact ⟨l,thin k kk,thin l ll,hl,by linarith only [h,hl]⟩
  have np : 0 < (n:ℚ)+1 := by positivity
  have plus (k : I) (h : 0 ≤ p k + lin (a k) (σ k).val + v k * ((n:ℚ)+1)) :
      k = i ∧ p j + lin (a j) (σ k).val + v j * ((n:ℚ)+1) < 0 ∧
        0 ≤ p j + lin (a j) (σ j).val - v j * ((n:ℚ)+1) := by
    obtain ⟨l,hk,hl,u,w⟩ := jump k 1 (.inl rfl) (by simpa using h)
    simp only [Int.cast_one,mul_one] at u w
    have ki := hk.resolve_right (by
      rintro rfl
      linarith only [own k,h,mul_neg_of_neg_of_pos vj np])
    have lj := hl.resolve_left (by
      rintro rfl
      linarith only [own l,w,mul_pos vi np])
    subst l
    exact ⟨ki,u,w⟩
  have minus (k : I) (h : 0 ≤ p k + lin (a k) (σ k).val - v k * ((n:ℚ)+1)) :
      k = j ∧ p i + lin (a i) (σ k).val - v i * ((n:ℚ)+1) < 0 ∧
        0 ≤ p i + lin (a i) (σ i).val + v i * ((n:ℚ)+1) := by
    obtain ⟨l,hk,hl,u,w⟩ := jump k (-1) (.inr rfl) (by simpa [sub_eq_add_neg] using h)
    simp only [Int.cast_neg,Int.cast_one,mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg] at u w
    have kj := hk.resolve_left (by
      rintro rfl
      linarith only [own k,h,mul_pos vi np])
    have li := hl.resolve_right (by
      rintro rfl
      linarith only [own l,w,mul_neg_of_neg_of_pos vj np])
    subst l
    exact ⟨kj,u,w⟩
  have both : p j + lin (a j) (σ i).val + v j * ((n:ℚ)+1) < 0 ∧
      p i + lin (a i) (σ j).val - v i * ((n:ℚ)+1) < 0 := by
    rcases out with h | h
    · obtain ⟨rfl,u,w⟩ := plus r h
      exact ⟨u,(minus j w).2.1⟩
    · obtain ⟨rfl,u,w⟩ := minus r h
      exact ⟨(plus i w).2.1,u⟩
  have bound (k l : I) :
      0 ≤ p k + (lin (a k) (σ l).val +
      (if (σ l).val (.inl false) then -a k (.inl false) else a k (.inl false))) := by
    have h := keep k _ (odd_flip (σ l) (.inl false)) 0 (.inl rfl)
    rw [flip_value] at h
    simpa using h
  have b1 (k : I) := bound k i
  have b2 (k : I) := bound k j
  have ei : (σ i).val (.inl false) = true := by rw [hi]; rfl
  have ej : (σ j).val (.inl false) = false := by rw [hj]; rfl
  simp only [ei,ej,ite_true,Bool.false_eq_true,ite_false] at b1 b2
  refine ⟨n, ⟨vi,?_,?_⟩, ⟨neg_pos.mpr vj,?_,?_⟩⟩
  · linarith only [(before i).1,b1 i]
  · linarith only [both.2,b2 i]
  · linarith only [(before j).2,b2 j]
  · linarith only [both.1,b1 j]

end QCube
