import QAllocateBits

/-! Assign distinct tails while obeying one arbitrary bit constraint. -/
namespace QCube.Allocation

variable {m : ℕ} {R : Type}

abbrev Sites (m : ℕ) := Fin (m + 6)

def uniform (c : Cube (Sites m)) : Prop :=
  ∀ i j : Sites m, i.val < 4 → j.val < 4 → c (.inr i) = c (.inr j)

def dataAt (d : Fin m → Bool) (i : Sites m) : Bool :=
  if h : i.val < 6 then false else d ⟨i.val - 6, by omega⟩

def raw (d : Fin m → Bool) (h : Bool) : Cube (Sites m) :=
  Sum.elim (fun _ => h) (fun i => dataAt d i ^^ h)

/-- Either use the word as it stands or change an unprescribed correction bit. -/
theorem correct (b : Cube (Sites m)) (q : Option (Bit (Sites m) × Bool))
    (ok : obey b q) :
    ∃ o : Label (Sites m), obey o.val q ∧
      (∀ i, o.val (.inl i) = b (.inl i)) ∧
      ∀ i : Sites m, i.val < 4 ∨ 6 ≤ i.val → trail o i = b (.inr i) := by
  rcases Nat.mod_two_eq_zero_or_one (weight b) with h | h
  · let p : Sites m := ⟨4, by omega⟩
    let p' : Sites m := ⟨5, by omega⟩
    have hfree : ∃ j : Sites m, 4 ≤ j.val ∧ j.val < 6 ∧
        ∀ v, q ≠ some (.inr j, v) := by
      by_cases left : ∀ v, q ≠ some (.inr p, v)
      · exact ⟨p, le_rfl, by change 4 < 6; decide, left⟩
      · refine ⟨p', by change 4 ≤ 5; decide, by change 5 < 6; decide, ?_⟩
        intro v hv
        apply left
        intro w hw
        have e : p' = p := Sum.inr.inj (Prod.mk.inj (Option.some.inj (hv.symm.trans hw))).1
        have ee := congrArg Fin.val e
        change 5 = 4 at ee
        contradiction
    obtain ⟨j, j4, j6, free⟩ := hfree
    refine ⟨⟨flip b (.inr j), odd_flip h _⟩, ?_, ?_, ?_⟩
    · intro i v e
      have ne : i ≠ .inr j := by
        rintro rfl
        exact free v e
      simp [flip, ne, ok i v e]
    · intro i
      simp [flip]
    · intro i hi
      have ne : i ≠ j := by rintro rfl; omega
      simp [trail, flip, ne]
  · exact ⟨⟨b, h⟩, ok, fun _ => rfl, fun _ _ => rfl⟩

theorem word (d : Fin m → Bool) (q : Option (Bit (Sites m) × Bool)) :
    ∃ o : Label (Sites m), obey o.val q ∧
      (∀ i, o.val (.inl i) = o.val (.inl false)) ∧
      ∃ h : Bool, ∀ i : Sites m, i.val < 4 ∨ 6 ≤ i.val → trail o i = (dataAt d i ^^ h) := by
  have hh : ∃ h, obey (raw d h) q := by
    rcases q with _ | ⟨i,v⟩
    · exact ⟨false, fun _ _ h => by contradiction⟩
    · cases i with
      | inl e =>
        refine ⟨v, ?_⟩
        intro j w eq
        cases eq
        rfl
      | inr i =>
        refine ⟨dataAt d i ^^ v, ?_⟩
        intro j w eq
        cases eq
        change (dataAt d i ^^ (dataAt d i ^^ v)) = v
        cases dataAt d i <;> cases v <;> rfl
  obtain ⟨h, ho⟩ := hh
  obtain ⟨o, oq, front, back⟩ := correct _ _ ho
  exact ⟨o, oq, fun i => (front i).trans (front false).symm, h, back⟩

structure Listing (m : ℕ) (R : Type) where
  tag : R → Label (Sites m)
  unique : Function.Injective (fun r => trail (tag r))
  front : ∀ r b, (tag r).val (.inl b) = (tag r).val (.inl false)
  plain : ∀ r, uniform (tag r).val

theorem listings (code : R ↪ (Fin m → Bool)) (q : R → Option (Bit (Sites m) × Bool)) :
    ∃ t : Listing m R, ∀ r, obey (t.tag r).val (q r) := by
  choose name hq hf hh using fun r => word (code r) (q r)
  choose value hv using hh
  have first (r : R) (i : Sites m) (hi : i.val < 4) : trail (name r) i = value r := by
    rw [hv r i (.inl hi)]
    simp [dataAt, show i.val < 6 by omega]
  have unique : Function.Injective (fun r => trail (name r)) := by
    intro r s hrs
    have eq : value r = value s := by
      let i : Sites m := ⟨0, by omega⟩
      exact (first r i (by change 0 < 4; decide)).symm.trans ((congrFun hrs i).trans (first s i (by change 0 < 4; decide)))
    apply code.injective
    funext i
    let j : Sites m := ⟨i.val + 6, by omega⟩
    have late : 6 ≤ j.val := by dsimp [j]; omega
    have same := (hv r j (.inr late)).symm.trans ((congrFun hrs j).trans (hv s j (.inr late)))
    rw [eq] at same
    have hdata (d : Fin m → Bool) : dataAt d j = d i := by
      simp [dataAt, j]
    rw [hdata, hdata] at same
    cases v : value s <;> simp [v] at same <;> exact same
  refine ⟨⟨name, unique, hf, ?_⟩, hq⟩
  intro r i j hi hj
  exact (first r i hi).trans (first r j hj).symm

theorem Listing.nonzero (t : Listing m R) (r : R) : trail (t.tag r) ≠ fun _ => false := by
  intro ht
  have impossible (b : Label (Sites m)) (front : ∀ i, b.val (.inl i) = false)
      (back : trail b = fun _ => false) : False := by
    have ez : b.val = fun _ => false := by
      funext i
      cases i with
      | inl i => exact front i
      | inr j => exact congrFun back j
    have h := b.property
    rw [ez] at h
    simp [weight] at h
  cases w : (t.tag r).val (.inl false) with
  | false => exact impossible _ (fun i => (t.front r i).trans w) ht
  | true =>
    apply impossible (reversed (t.tag r)) _ ((reversed_tail _).trans ht)
    intro i
    rw [reversed_front, t.front r i, w]
    rfl

end QCube.Allocation
