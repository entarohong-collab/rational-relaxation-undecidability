import QAllocate
import QAllocateSharpCount

/-! Independent assignments to comparison layers and simultaneous auxiliary permutations. -/

namespace QCube.Allocation.SharpBook

open scoped Classical

variable {m : ℕ} {L A R : Type} [Fintype R]

/-- Greedy selection avoids the two distinguished labels in addition to the
labels already selected for earlier requests. -/
private theorem select {Y : Type} [Fintype Y] (head : Bool → Y) (P : R → Y → Prop)
    (enough : ∀ r, Fintype.card R + 2 ≤ Fintype.card {y // P r y}) :
    ∃ g : R → Y, Function.Injective g ∧ (∀ b r, head b ≠ g r) ∧ ∀ r, P r (g r) := by
  have fill (s : Finset R) : ∃ f : R → Y,
      (∀ r ∈ s, P r (f r) ∧ ∀ b, head b ≠ f r) ∧
      ∀ r ∈ s, ∀ t ∈ s, f r = f t → r = t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => head false,by simp⟩
    | @insert r s hr ih =>
      obtain ⟨f,hf,inj⟩ := ih
      let blocked := insert (head false) (insert (head true) (s.image f))
      have room : blocked.card < Fintype.card {y // P r y} := by
        have h₁ := Finset.card_insert_le (head false) (insert (head true) (s.image f))
        have h₂ := Finset.card_insert_le (head true) (s.image f)
        have h₃ : (s.image f).card ≤ s.card := Finset.card_image_le
        have h₄ := Finset.card_le_univ (insert r s)
        rw [Finset.card_insert_of_notMem hr] at h₄
        have h₅ := enough r
        unfold blocked
        omega
      obtain ⟨y,hp,out⟩ : ∃ y, P r y ∧ y ∉ blocked := by
        by_contra! no
        let embed (y : {y // P r y}) : ↥blocked := ⟨y.val,no y.val y.property⟩
        have hinj : Function.Injective embed :=
          fun _ _ eq => Subtype.ext (congrArg (fun b : ↥blocked => b.val) eq)
        have hh := Fintype.card_le_of_injective embed hinj
        rw [Fintype.card_coe] at hh
        exact (not_le.mpr room) hh
      have fresh (t : R) (ht : t ∈ s) : f t ≠ y := by
        intro h
        apply out
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨t,ht,h⟩))
      have sep (b : Bool) : head b ≠ y := by
        intro h
        apply out
        rw [← h]
        cases b <;> simp [blocked]
      let g (i : R) := if i = r then y else f i
      have old (i : R) (hi : i ∈ s) : g i = f i :=
        ite_eq_right (by rintro rfl; exact hr hi)
      have new : g r = y := ite_eq_left rfl
      refine ⟨g,?_,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [new]
          exact ⟨hp,sep⟩
        rw [old i hi]
        exact hf i hi
      · intro i hi j hj eq
        rcases Finset.mem_insert.mp hi with ei | insi
        · subst i
          rcases Finset.mem_insert.mp hj with ej | insj
          · exact ej.symm
          exact False.elim (fresh j insj ((old j insj).symm.trans (eq.symm.trans new)))
        rcases Finset.mem_insert.mp hj with ej | insj
        · subst j
          exact False.elim (fresh i insi ((old i insi).symm.trans (eq.trans new)))
        exact inj i insi j insj ((old i insi).symm.trans (eq.trans (old j insj)))
  obtain ⟨g,hg,inj⟩ := fill Finset.univ
  exact ⟨g,fun i j => inj i (Finset.mem_univ _) j (Finset.mem_univ _),
    fun b i => (hg i (Finset.mem_univ _)).2 b,fun i => (hg i (Finset.mem_univ _)).1⟩

omit [Fintype R] in
private theorem extend_inj (tag : R → Label (Sites m)) (inj : Function.Injective tag)
    (sep : ∀ b r, headLabel b ≠ tag r) :
    Function.Injective (Sum.elim headLabel tag) := by
  rintro (s | r) (s' | r') h
  · change headLabel s = headLabel (C := Sites m) s' at h
    cases s <;> cases s'
    · rfl
    · exact False.elim (heads_differ h)
    · exact False.elim (heads_differ h.symm)
    · rfl
  · exact False.elim (sep s r' h)
  · exact False.elim (sep s' r h.symm)
  · exact congrArg Sum.inr (inj h)

private theorem switchPerm (tag : R → Label (Sites m)) (inj : Function.Injective tag)
    (sep : ∀ b r, headLabel b ≠ tag r)
    (q : R → Option (Bit (Sites m) × Bool)) (hr : Fintype.card R + 2 ≤ 2^(m+3)) :
    ∃ σ : Equiv.Perm (Label (Sites m)),
      (∀ b, σ (headLabel b) = headLabel b) ∧
      ∀ r, uniform (σ (tag r)).val ∧ obey (σ (tag r)).val (q r) := by
  obtain ⟨t,ti,ts,ht⟩ := select headLabel (fun r => allowed true (q r))
    (fun r => hr.trans (comparison_count _))
  obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair _ _
    (extend_inj tag inj sep) (extend_inj t ti ts)
  refine ⟨σ,fun b => h (.inl b),fun r => ?_⟩
  have e : σ (tag r) = t r := h (.inr r)
  rw [e]
  exact ht r

/-- Each auxiliary job starts with two zero bits. Its tail identifies it
uniquely, so simultaneous changes to the two front bits preserve all tails. -/
private theorem auxPerm (tag : R → Label (Sites m)) (inj : Function.Injective tag)
    (front : ∀ r b, (tag r).val (.inl b) = false)
    (side : Bool → Bool) (pair : R → Bool) (split : side false ≠ side true) :
    ∃ σ : Equiv.Perm (Label (Sites m)),
      (∀ s, σ (headLabel s) = headLabel (side s)) ∧
      (∀ r b, (σ (tag r)).val (.inl b) = pair r) ∧
      ∀ i, trail (σ i) = trail i := by
  have distinct : Function.Injective (fun r => trail (tag r)) := by
    intro r t eq
    apply inj
    apply Subtype.ext
    funext i
    cases i with
    | inl b => exact (front r b).trans (front t b).symm
    | inr i => exact congrFun eq i
  have nonzero (r : R) : trail (tag r) ≠ fun _ => false := by
    intro ht
    have eq : (tag r).val = fun _ => false := by
      funext i
      cases i with
      | inl b => exact front r b
      | inr i => exact congrFun ht i
    have h := (tag r).property
    rw [eq] at h
    simp [weight] at h
  let change (c : Sites m → Bool) :=
    if c = (fun _ => false) then side false else
      decide (∃ r, trail (tag r) = c ∧ pair r = true)
  refine ⟨onTails change,?_,?_,trail_onTails change⟩
  · intro s
    have test : change (trail (headLabel s)) = side false := by
      have hz : trail (headLabel (C := Sites m) s) = (fun _ => false) := rfl
      simp [change,hz]
    rw [onTails_apply,test]
    have eq : side true = !(side false) := Bool.eq_not_of_ne split.symm
    cases s <;> cases hs : side false <;> simp [eq,hs,reversed_peak]
  · intro r b
    have test : change (trail (tag r)) = pair r := by
      simp only [change,nonzero r,↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨i,h,p⟩
        exact distinct h ▸ p
      · exact fun h => ⟨r,rfl,h⟩
    rw [onTails_apply,test]
    cases e : pair r <;> simp [front]

end QCube.Allocation.SharpBook

namespace QCube
open Allocation Allocation.SharpBook

/-- With m+6 tail coordinates the comparison layers allow 2^(m+3)
requests including the two distinguished labels. -/
theorem allocate_prefix {m : ℕ} {L A R : Type} [Fintype R]
    (hr : Fintype.card R + 2 ≤ 2^(m+3)) (u : Request (Fin (m+6)) L A R) :
    Nonempty (Book u) := by
  classical
  have cap : Fintype.card R + 2 ≤ 2^(m+4) := by
    rw [show m+4 = m+3+1 by omega, pow_succ]
    omega
  obtain ⟨tag,inj,sep,ht⟩ := SharpBook.select headLabel
    (fun r => allowed false (tailRequest (u.tail r))) (fun r => cap.trans (auxiliary_count _))
  choose sw hs using fun l => switchPerm tag inj sep (fun r => u.sw r l) hr
  choose aux ha using fun a => auxPerm tag inj (fun r => (ht r).1)
    (fun s => u.side s a) (fun r => u.pair r a) (u.split a)
  refine ⟨⟨headLabel,⟨tag,inj⟩,sw,aux,(fun l i => color (sw l i).val),
    sep,heads_differ,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro l s
    rw [(hs l).1 s]
    rfl
  · intro a s
    rw [(ha a).1 s]
    rfl
  · exact fun r l => ((hs l).2 r).2
  · intro r a j v eq
    change trail (aux a (tag r)) j = v
    rw [(ha a).2.2]
    exact (ht r).2 (.inr j) v (by rw [eq]; rfl)
  · exact fun r a b => (ha a).2.1 r b
  · exact fun a a' i j => congrFun (((ha a).2.2 i).trans ((ha a').2.2 i).symm) j
  · intro l b hb v
    obtain ⟨o,off,cv,nei⟩ := both_colors b hb v
    refine ⟨(sw l).symm o,?_,?_,?_,?_⟩
    · intro s e
      have eq : headLabel s = o := ((hs l).1 s).symm.trans ((sw l).eq_symm_apply.mp e)
      apply off
      rw [← eq]
      exact fun _ _ _ _ => rfl
    · intro r e
      have eq : sw l (tag r) = o := (sw l).eq_symm_apply.mp e
      exact off (eq ▸ ((hs l).2 r).1)
    · simpa only [Equiv.apply_symm_apply] using cv
    · simpa only [Equiv.apply_symm_apply] using nei

/-- The 78-dimensional example has 422 requests on twelve tail coordinates. -/
theorem allocate_twelve {L A R : Type} [Fintype R] (hr : Fintype.card R ≤ 422)
    (u : Request (Fin 12) L A R) : Nonempty (Book u) := by
  exact allocate_prefix (m := 6) (by omega) u

end QCube
