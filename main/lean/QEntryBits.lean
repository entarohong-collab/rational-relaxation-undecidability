import QMinimum
import QFamilyIndex
import Mathlib.SetTheory.Cardinal.Finite

/-! The two even words with zero tail have only the central time. -/
namespace QGrid.Indexing
open QCube Fintype

abbrev EvenWord (C : Type) [Fintype C] := {b : Cube C // weight b % 2 = 0}
abbrev ThickWord (C : Type) [Fintype C] := {b : EvenWord C // ¬zeroTail b.val}

variable (C : Type) [Fintype C] [DecidableEq C]

theorem even_card : card (EvenWord C) = 2 ^ (card C + 1) := by
  let e : EvenWord C ≃ {b : Cube C // ¬ weight b % 2 = 1} :=
    Equiv.subtypeEquivRight (fun b => by omega)
  rw [card_congr e, card_subtype_compl]
  change card (Cube C) - card (Label C) = _
  rw [QGrid.labels, card_fun, card_sum, card_bool]
  rw [show 2 + card C = (card C + 1) + 1 by omega, pow_succ 2 (card C + 1)]
  omega

omit [DecidableEq C] in
theorem axis_card : Nat.card {b : EvenWord C // zeroTail b.val} = 2 := by
  let f : {b : EvenWord C // zeroTail b.val} → Bool := fun b => b.val.val (.inl false)
  suffices Function.Bijective f by
    rw [Nat.card_eq_of_bijective f this, Nat.card_eq_fintype_card, card_bool]
  constructor
  · intro b c h
    have hs : b.val.val (.inl false) = c.val.val (.inl false) := h
    have h₁ := b.val.property
    have h₂ := c.val.property
    have e₁ := b.property
    have e₂ := c.property
    unfold zeroTail at e₁ e₂
    unfold weight at h₁ h₂
    rw [Fintype.sum_sum_type, Fintype.sum_bool] at h₁ h₂
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rcases i with (_ | _) | j
    · exact hs
    · cases a : c.val.val (.inl false) <;> cases d : b.val.val (.inl true) <;>
        cases e : c.val.val (.inl true) <;>
          simp [hs, a, d, e, e₁, e₂] at h₁ h₂ ⊢
    · exact (e₁ j).trans (e₂ j).symm
  · intro x
    have h : weight (face x x (fun _ : C => false)) % 2 = 0 := by
      unfold weight
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      cases x <;> simp [face]
    exact ⟨⟨⟨_,h⟩, fun _ => rfl⟩,rfl⟩

theorem thick_card : Nat.card (ThickWord C) = 2 ^ (card C + 1) - 2 := by
  classical
  have h := axis_card C
  rw [Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun b : EvenWord C => zeroTail b.val)).trans
    (by rw [even_card, h])

/-- Encode the noncentral times without choosing an order on the labels. -/
abbrev Tick := {t : ℤ // |t| ≤ 2 ∧ t ≠ 0}

theorem tick_card : Nat.card Tick = 4 := by
  let f : Fin 4 → Tick := fun i =>
    ⟨if i.val < 2 then (i.val : ℤ) - 2 else i.val - (1 : ℤ), by split <;> rw [abs_le] <;> omega⟩
  suffices Function.Bijective f by
    rw [← Nat.card_eq_of_bijective f this, Nat.card_eq_fintype_card, card_fin]
  constructor
  · intro a b eq
    have h := congrArg Subtype.val eq
    simp only [f] at h
    apply Fin.ext
    split at h <;> split at h <;> omega
  · rintro ⟨t,h,h'⟩
    have b := abs_le.mp h
    let i : Fin 4 := ⟨if t < 0 then (t+2).toNat else (t+1).toNat, by split <;> omega⟩
    refine ⟨i, Subtype.ext ?_⟩
    simp only [f,i]
    split_ifs <;> omega

instance : Finite Tick := Finite.of_injective
  (fun t : Tick => (⟨(t.val+2).toNat, by have := abs_le.mp t.property.1; omega⟩ : Fin 5))
  (by
    intro t u e
    have h : (t.val+2).toNat = (u.val+2).toNat := congrArg Fin.val e
    have ht := abs_le.mp t.property.1
    have hu := abs_le.mp u.property.1
    exact Subtype.ext (by omega))

end QGrid.Indexing
