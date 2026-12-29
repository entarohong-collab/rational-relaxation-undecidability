import QCross
import QChart

/-! Recover the same two rational forms from the local charts. -/
namespace QChart
open QCube QPacket

variable {L W C J : Type} [Fintype L] [Fintype W] [Fintype C] [DecidableEq L]
    [DecidableEq C]

/-- In a comparison layer one integer line per cube point suffices.
All auxiliary layers are examined at their designated time only. -/
def Reading (m : Mode L C J) (t : L → ℤ) : Prop :=
  t = 0 ∨ ∃ (l : L) (z : ℤ), m = .inl l ∧ t = Pi.single l z

def Sampled (D : Tests L W J) (F : Label C → Row L W C J) : Prop :=
  ∀ m b r t, Chart m b r → Reading m t →
    ((∀ i, 0 ≤ score D (F i) m b r t) ↔ Listed m b r t)

omit [DecidableEq L] in
private theorem time_zero (a : L → ℚ) : timer a 0 = 0 := by
  simp [timer]

private theorem time_one (a : L → ℚ) (l : L) (t : ℤ) :
    timer a (Pi.single l t) = a l * t := by
  unfold timer
  rw [Finset.sum_eq_single l]
  · rw [Pi.single_eq_same]
  · intro k _ ne
    rw [Pi.single_eq_of_ne ne,Int.cast_zero,mul_zero]
  · simp

private theorem readings (D : Tests L W J) (F : Label C → Row L W C J)
    (ok : Sampled D F) (m : Mode L C J) :
    ∃ σ : Label C ≃ Label C, ∀ i,
      (F i).base m + lin ((F i).bit m) (σ i).val < 0 ∧
      ∀ z, posSide ((σ i).val z) ((F i).bit m z) := by
  apply owners rfl
  · intro i b h
    have k := (ok m b false 0 (.inl rfl) (.inl rfl)).mpr (.inl ⟨rfl,h,.inl rfl⟩) i
    simpa [score,time_zero] using k
  · intro o
    by_contra! h
    have hl := (ok m o.val false 0 (.inl rfl) (.inl rfl)).mp (fun i => by
      simpa [score,time_zero] using h i)
    rcases hl with ⟨_,h0,_⟩ | ⟨h0,_⟩
    · exact Nat.zero_ne_one (h0.symm.trans o.property)
    · contradiction

omit [DecidableEq C] in
private theorem switch_test (D : Tests L W J) (F : Label C → Row L W C J)
    (ok : Sampled D F) (l : L) (b : Cube C) (t : ℤ) :
    (∀ i, 0 ≤ (F i).base (.inl l) + lin ((F i).bit (.inl l)) b + (F i).time l * t) ↔
    Listed (gate C J l) b false (Pi.single l t) := by
  rw [← ok _ _ _ _ (.inl rfl) (.inr ⟨l,t,rfl,rfl⟩)]
  simp [score,time_one]

private theorem clock (D : Tests L W J) (F : Label C → Row L W C J)
    (ok : Sampled D F) (l : L) (σ : Label C ≃ Label C)
    (own : ∀ i, (F i).base (.inl l) + lin ((F i).bit (.inl l)) (σ i).val < 0)
    (i j : Label C) (hi : (σ i).val = peak false) (hj : (σ j).val = peak true)
    (vi : 0 < (F i).time l) (vj : (F j).time l < 0) :
    ∃ n : ℕ, Window n (-((F i).vec.a l)) ((F i).vec.t l) ∧
      Window n ((F j).vec.a l) (-((F j).vec.t l)) := by
  refine crossing σ (fun r => (F r).base (.inl l))
    (fun r => (F r).bit (.inl l)) (fun r => (F r).time l) own ?_ ?_
    ⟨i, vi.ne'⟩ i j hi hj vi vj
  · intro k b hb t ht
    apply (switch_test D F ok l b t).mpr _ k
    refine .inl ⟨rfl,hb,?_⟩
    rcases ht with rfl | ⟨hne,h⟩
    · exact .inl (by simp)
    · exact .inr ⟨hne,t,h,rfl⟩
  · intro o t
    by_contra! h
    rcases (switch_test D F ok l o.val t).mp h with ⟨_,h0,_⟩ | ⟨h0,_⟩
    · exact Nat.zero_ne_one (h0.symm.trans o.property)
    · contradiction

theorem decode_sampled [Nonempty L] [Nonempty C] (D : Tests L W J) (good : Good D)
    (F : Label C → Row L W C J) (coh : ∀ i, Coherent D (F i))
    (ok : Sampled D F) : Solvable D := by
  classical
  choose σ own using readings D F ok
  have pay (m : Mode L C J) (i : Label C)
      (h : Chart m (σ m i).val true) : 0 < extra D (F i) m := by
    have a := (ok m (σ m i).val true 0 h (.inl rfl)).mpr (.inr ⟨rfl,rfl⟩) i
    simp [score,time_zero] at a
    linarith only [a,(own m i).1]
  have copyTail (i : Label C) (m n : (L × C) ⊕ J)
      (z : C) : (σ (.inr m) i).val (.inr z) = (σ (.inr n) i).val (.inr z) := by
    have h := (own (.inr m) i).2 (.inr z)
    rw [(coh i).1 m n z] at h
    exact side_unique h ((own (.inr n) i).2 (.inr z))
  obtain ⟨jf,jg,kf,kg,_⟩ := good.1
  let ref : Bool → J := fun b => if b then jg else jf
  have kind (b : Bool) : D.kind (ref b) = b := by
    cases b
    · exact kf
    · exact kg
  let idx := fun b => (σ (cal L C (ref b))).symm ⟨peak true,peak_odd true⟩
  have root (b : Bool) : (σ (cal L C (ref b)) (idx b)).val = peak true := by
    simp only [idx,Equiv.apply_symm_apply]
  have tail (b : Bool) (n : (L × C) ⊕ J) : zeroTail (σ (.inr n) (idx b)).val := by
    intro z
    rw [copyTail (idx b) n (.inr (ref b)) z]
    change (σ (cal L C (ref b)) (idx b)).val (.inr z) = false
    rw [root]
    rfl
  have same (j : J) : (σ (cal L C j) (idx (D.kind j))).val = peak true := by
    let b := D.kind j
    have u := (own (cal L C j) (idx b)).2 (.inl false)
    rw [(coh (idx b)).2 j (ref b) (kind b).symm] at u
    have w := side_unique u ((own (cal L C (ref b)) (idx b)).2 (.inl false))
    rw [root b] at w
    rcases peak_of_zero _ (tail b (.inr j)) with h | h
    · change (σ (cal L C j) (idx b)).val = peak false at h
      rw [h] at w
      contradiction
    · exact h
  let f := fun b => (F (idx b)).vec
  have signs : Signs D f := by
    intro j
    exact pay (cal L C j) (idx (D.kind j)) (.inr (same j))
  have moving (b : Bool) (l : L) : zeroTail (σ (.inl l) (idx b)).val := by
    intro z
    have h : 0 < (F (idx b)).bit (.inl l) (.inr z) :=
      pay (sync J (l,z)) (idx b) (.inr (peak_of_zero _ (tail b (.inl (l,z)))))
    exact side_unique ((own (.inl l) (idx b)).2 (.inr z)) (b := _) (c := false) h
  refine ⟨f, signs, ?_⟩
  intro l
  obtain ⟨af,tf,ag,tg⟩ := good.2.2.2 f signs l
  refine clock D F ok l (σ (.inl l)) (fun i => (own (.inl l) i).1)
    (idx false) (idx true) ?_ ?_ tf tg
  · rcases peak_of_zero _ (moving false l) with h | h
    · exact h
    · have hh := (own (.inl l) (idx false)).2 (.inl false)
      rw [h] at hh
      exact False.elim ((not_lt.mpr (le_of_lt af)) hh)
  · rcases peak_of_zero _ (moving true l) with h | h
    · have hh := (own (.inl l) (idx true)).2 (.inl false)
      rw [h] at hh
      exact False.elim ((not_lt.mpr (le_of_lt ag)) hh)
    · exact h

end QChart
