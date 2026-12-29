import QEntryBits

/-! Count the actual records. The equality uses all the chart restrictions. -/
namespace QGrid.Indexing
open QChart QCube Fintype

abbrev Positions (L C J : Type) [Fintype C] :=
  (Mode L C J × EvenWord C) ⊕ (L × ThickWord C × Tick) ⊕ ((L × C) × Bool) ⊕ J

variable {L C J : Type} [DecidableEq L] [Fintype C]

def position : Positions L C J → Entry L C J
  | .inl (m,b) => ⟨m,b.val,false,0,.inl rfl,.inl ⟨rfl,b.property,.inl rfl⟩⟩
  | .inr (.inl (l,b,t)) =>
    ⟨.inl l,b.val.val,false,Pi.single l t.val,.inl rfl,
      .inl ⟨rfl,b.val.property,.inr ⟨b.property,t.val,t.property.1,rfl⟩⟩⟩
  | .inr (.inr (.inl (h,s))) =>
    ⟨sync J h,peak s,true,0,.inr (by cases s <;> simp),.inr ⟨rfl,rfl⟩⟩
  | .inr (.inr (.inr j)) =>
    ⟨cal L C j,peak true,true,0,.inr rfl,.inr ⟨rfl,rfl⟩⟩

private theorem tick_ne (l : L) (t : Tick) : Pi.single l t.val ≠ (0 : L → ℤ) := by
  intro h
  exact t.property.2 (by simpa using congrFun h l)

omit [Fintype C] in
private theorem peak_inj {i j : Bool} (h : peak (C := C) i = peak j) : i = j := by
  have e := congrFun h (.inl true)
  cases i <;> cases j <;> simp [peak] at e ⊢

theorem position_inj : Function.Injective (position (L := L) (C := C) (J := J)) := by
  intro a y e
  have m := congrArg Entry.layer e
  have x := congrArg Entry.bits e
  have r := congrArg Entry.moved e
  have t := congrArg Entry.time e
  clear e
  rcases a with ⟨u,b⟩|⟨l,b,u⟩|⟨h,i⟩|j <;>
    rcases y with ⟨v,c⟩|⟨l',c,v⟩|⟨h',i'⟩|j' <;>
    simp only [position,sync,cal,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Bool.false_eq_true,Bool.true_eq_false] at m x r t
  · rw [m, show b = c from Subtype.ext x]
  · exact False.elim (tick_ne l' v t.symm)
  · exact False.elim (tick_ne l u t)
  · subst l'
    have ev : u.val = v.val := by simpa using congrFun t l
    rw [show b = c from Subtype.ext (Subtype.ext x), show u = v from Subtype.ext ev]
  · rw [m, peak_inj x]
  · rw [m]

theorem position_surj : Function.Surjective (position (L := L) (C := C) (J := J)) := by
  rintro ⟨m,b,r,t,h,g⟩
  rcases g with ⟨rfl,hb,rfl|ht⟩|⟨rfl,rfl⟩
  · exact ⟨.inl (m, ⟨b,hb⟩),rfl⟩
  · rcases m with l|a
    · obtain ⟨big,u,hu,rfl⟩ := ht
      by_cases hz : u = 0
      · subst u
        exact ⟨.inl (.inl l, ⟨b,hb⟩),same rfl rfl rfl (by simp [position])⟩
      · exact ⟨.inr (.inl (l,⟨⟨b,hb⟩,big⟩,⟨u,hu,hz⟩)),rfl⟩
    · contradiction
  · rcases m with l|a|j <;> simp only [Chart,Bool.true_eq_false,false_or] at h
    · rcases h with rfl|rfl
      · exact ⟨.inr (.inr (.inl (a,false))),rfl⟩
      · exact ⟨.inr (.inr (.inl (a,true))),rfl⟩
    · subst b
      exact ⟨.inr (.inr (.inr j)),rfl⟩

def population (m a h : ℕ) : ℕ :=
  let k := 2 ^ (a+1)
  (m+m*a+h)*k + 4*m*(k-2) + 2*m*a + h

theorem entry_card [Fintype L] [Fintype J] [DecidableEq C] :
    Nat.card (Entry L C J) = population (card L) (card C) (card J) := by
  rw [← Nat.card_eq_of_bijective position ⟨position_inj,position_surj⟩]
  classical
  let _ : Fintype Tick := Fintype.ofFinite Tick
  unfold Positions
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod,
      Nat.card_prod, Nat.card_prod, thick_card, tick_card]
  simp only [Nat.card_eq_fintype_card,Mode,card_sum,card_prod,card_bool,even_card]
  unfold population
  ring

end QGrid.Indexing
