import QAllocateCode

/-! Switch permutations and auxiliary permutations on the same label set. -/
namespace QCube.Allocation

variable {m : ℕ} {R : Type}

theorem Listing.separate (t : Listing m R) (s : Bool) (r : R) :
    headLabel s ≠ t.tag r := by
  intro h
  apply t.nonzero r
  rw [← h]
  rfl

theorem Listing.injective (t : Listing m R) : Function.Injective t.tag :=
  fun _ _ h => t.unique (congrArg trail h)

def Listing.all (t : Listing m R) : Bool ⊕ R → Label (Sites m) :=
  Sum.elim headLabel t.tag

theorem Listing.all_inj (t : Listing m R) : Function.Injective t.all := by
  rintro (s | r) (s' | r') h
  · change headLabel s = headLabel (C := Sites m) s' at h
    cases s <;> cases s'
    · rfl
    · exact False.elim (heads_differ h)
    · exact False.elim (heads_differ h.symm)
    · rfl
  · exact False.elim (t.separate s r' h)
  · exact False.elim (t.separate s' r h.symm)
  · exact congrArg Sum.inr (t.injective h)

theorem Listing.switch [Fintype R] (t t' : Listing m R) :
    ∃ σ : Equiv.Perm (Label (Sites m)),
      (∀ s, σ (headLabel s) = headLabel s) ∧
      ∀ r, σ (t.tag r) = t'.tag r := by
  obtain ⟨σ, h⟩ := Equiv.Perm.exists_extending_pair t.all t'.all t.all_inj t'.all_inj
  exact ⟨σ, fun s => h (.inl s), fun r => h (.inr r)⟩

theorem Listing.auxiliary (t : Listing m R) (side : Bool → Bool) (pair : R → Bool)
    (hne : side false ≠ side true) :
    ∃ σ : Equiv.Perm (Label (Sites m)),
      (∀ s, σ (headLabel s) = headLabel (side s)) ∧
      (∀ r b, (σ (t.tag r)).val (.inl b) = pair r) ∧
      ∀ i, trail (σ i) = trail i := by
  classical
  let change (r : R) := (t.tag r).val (.inl false) ^^ pair r
  let p (c : Sites m → Bool) :=
    if c = (fun _ => false) then side false else
      decide (∃ r, trail (t.tag r) = c ∧ change r = true)
  refine ⟨onTails p, ?_, ?_, trail_onTails p⟩
  · intro s
    have test : p (trail (headLabel s)) = side false := by
      have hz : trail (headLabel (C := Sites m) s) = (fun _ => false) := rfl
      simp [p, hz]
    rw [onTails_apply, test]
    have h : side true = !(side false) := Bool.eq_not_of_ne hne.symm
    cases s <;> cases hh : side false <;> simp [h, hh, reversed_peak]
  · intro r b
    have test : p (trail (t.tag r)) = change r := by
      dsimp only [p]
      simp only [t.nonzero r, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨j, h, ch⟩
        have e : j = r := t.unique h
        exact e ▸ ch
      · exact fun h => ⟨r, rfl, h⟩
    rw [onTails_apply, test]
    dsimp only [change]
    split
    · next he =>
        rw [reversed_front, t.front r b]
        exact (show ∀ x y : Bool, (x ^^ y) = true → (!x) = y by decide) _ _ he
    · next he =>
        rw [t.front r b]
        exact (show ∀ x y : Bool, ¬ (x ^^ y) = true → x = y by decide) _ _ he

end QCube.Allocation
