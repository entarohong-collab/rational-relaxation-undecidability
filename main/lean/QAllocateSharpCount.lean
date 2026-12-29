import QAllocate

/-! Capacity of a single prescribed bit in the odd cube. -/

namespace QCube.Allocation.SharpBook

open scoped Classical

variable {m : ℕ}

/-- A comparison layer uses a constant prefix. An auxiliary layer starts at 00. -/
def shape (compareLayer : Bool) (b : Cube (Sites m)) : Prop :=
  if compareLayer then uniform b else ∀ i, b (.inl i) = false

def allowed (s : Bool) (q : Option (Bit (Sites m) × Bool)) (o : Label (Sites m)) : Prop :=
  shape s o.val ∧ obey o.val q

private def invert (s : Bool) (b : Cube (Sites m)) : Cube (Sites m) :=
  Sum.elim (fun e => if s then !(b (.inl e)) else b (.inl e)) (fun j => !(b (.inr j)))

private theorem invert_twice (s : Bool) (b : Cube (Sites m)) :
    invert s (invert s b) = b := by
  funext i
  cases i <;> cases s <;> simp [invert]

private theorem invert_shape {s : Bool} {b : Cube (Sites m)} (hb : shape s b) :
    shape s (invert s b) := by
  cases s with
  | false => exact hb
  | true =>
    change uniform b at hb
    change uniform (invert true b)
    intro i j hi hj
    exact congrArg Bool.not (hb i j hi hj)

private theorem flip_twice (b : Cube (Sites m)) (j : Sites m) :
    flip (flip b (.inr j)) (.inr j) = b := by
  funext i
  by_cases h : i = .inr j <;> simp [flip,h]

private theorem flip_shape {s : Bool} {b : Cube (Sites m)} (hb : shape s b)
    {j : Sites m} (hj : 4 ≤ j.val) : shape s (flip b (.inr j)) := by
  cases s with
  | false =>
    change ∀ i, b (.inl i) = false at hb
    change ∀ i, flip b (.inr j) (.inl i) = false
    intro i
    simp [flip,hb]
  | true =>
    change uniform b at hb
    change uniform (flip b (.inr j))
    intro i k hi hk
    have ni : i ≠ j := by rintro rfl; omega
    have nk : k ≠ j := by rintro rfl; omega
    simpa [flip,ni,nk] using hb i k hi hk

private theorem free_slot (q : Option (Bit (Sites m) × Bool)) :
    ∃ j : Sites m, 4 ≤ j.val ∧ ∀ v, q ≠ some (.inr j, v) := by
  let i : Sites m := ⟨4,by omega⟩
  let j : Sites m := ⟨5,by omega⟩
  by_cases h : ∀ v, q ≠ some (.inr i, v)
  · exact ⟨i,le_rfl,h⟩
  refine ⟨j,by change 4 ≤ 5; decide,?_⟩
  intro v hv
  apply h
  intro w hw
  have he : j = i := Sum.inr.inj (Prod.mk.inj (Option.some.inj (hv.symm.trans hw))).1
  have bad := congrArg Fin.val he
  change 5 = 4 at bad
  contradiction

private theorem orient (s : Bool) (q : Option (Bit (Sites m) × Bool))
    (front : ∀ e v, q = some (.inl e,v) → s = true)
    (b : Cube (Sites m)) (hb : shape s b) :
    ∃ c : Cube (Sites m), shape s c ∧ obey c q ∧ (c = b ∨ c = invert s b) := by
  rcases q with _ | ⟨i,v⟩
  · exact ⟨b,hb,by intro _ _ h; contradiction,.inl rfl⟩
  by_cases h : b i = v
  · refine ⟨b,hb,?_,.inl rfl⟩
    rintro j w e
    cases e
    exact h
  refine ⟨invert s b, invert_shape hb, ?_, .inr rfl⟩
  intro j w e
  cases e
  have eq := Bool.eq_not_of_ne (Ne.symm h)
  cases i with
  | inl i =>
    have hs := front i v rfl
    simpa [invert,hs] using eq.symm
  | inr i => exact eq.symm

/-- Two flags recover a raw word: whether it was complemented, and whether
a fixed free coordinate was flipped to restore odd parity. -/
private theorem count {U : Type} [Fintype U] (s : Bool)
    (q : Option (Bit (Sites m) × Bool))
    (front : ∀ e v, q = some (.inl e,v) → s = true)
    (seed : U → Cube (Sites m)) (inj : Function.Injective seed)
    (ok : ∀ x, shape s (seed x)) :
    Fintype.card U ≤ Fintype.card {o // allowed s q o} * 4 := by
  obtain ⟨j,hj,free⟩ := free_slot q
  let T := {o // allowed s q o} × Bool × Bool
  let undo (t : T) : Cube (Sites m) :=
    let c := if t.2.2 then flip t.1.val.val (.inr j) else t.1.val.val
    if t.2.1 then invert s c else c
  have liftWord (x : U) : ∃ t : T, undo t = seed x := by
    obtain ⟨b,hb,ob,back⟩ := orient s q front (seed x) (ok x)
    have repair : ∃ (o : {o // allowed s q o}) (e : Bool),
        (if e then flip o.val.val (.inr j) else o.val.val) = b := by
      rcases Nat.mod_two_eq_zero_or_one (weight b) with h | h
      · have accept : obey (flip b (.inr j)) q := by
          intro i v he
          have ne : i ≠ .inr j := by rintro rfl; exact free v he
          simpa [flip,ne] using ob i v he
        exact ⟨⟨⟨_,odd_flip h (.inr j)⟩,flip_shape hb hj,accept⟩,true,flip_twice b j⟩
      · exact ⟨⟨⟨b,h⟩,hb,ob⟩,false,rfl⟩
    obtain ⟨o,e,he⟩ := repair
    cases back with
    | inl hb => exact ⟨(o,false,e),he.trans hb⟩
    | inr hb => exact ⟨(o,true,e),(congrArg (invert s) (he.trans hb)).trans (invert_twice _ _)⟩
  choose f hf using liftWord
  have fi : Function.Injective f :=
    fun x y h => inj ((hf x).symm.trans ((congrArg undo h).trans (hf y)))
  simpa only [T,Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective f fi

private def seedWord (a : Bool × Bool × Bool × (Fin (m+2) → Bool)) : Cube (Sites m) :=
  Sum.elim (fun b => if b then a.1 else a.2.1)
    (fun i => if h : i.val < 4 then a.2.2.1 else a.2.2.2 ⟨i.val-4,by omega⟩)

private theorem seed_injective : Function.Injective (seedWord (m := m)) := by
  intro a b e
  refine Prod.ext (congrFun e (.inl true)) (Prod.ext (congrFun e (.inl false)) ?_)
  refine Prod.ext (congrFun e (.inr ⟨0,by omega⟩)) ?_
  funext i
  have eq := congrFun e (.inr ⟨i.val+4,by omega⟩)
  simpa [seedWord] using eq

theorem comparison_count (q : Option (Bit (Sites m) × Bool)) :
    2^(m+3) ≤ Fintype.card {o // allowed true q o} := by
  have hh : ∀ a, shape true (seedWord (m := m) a) := by
    intro a
    change uniform (seedWord a)
    intro i j hi hj
    simp [seedWord,hi,hj]
  have h := count true q (fun _ _ _ => rfl) seedWord seed_injective hh
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin] at h
  rw [show m+3 = m+2+1 by omega, pow_succ]
  omega

theorem auxiliary_count (q : Option (Sites m × Bool)) :
    2^(m+4) ≤ Fintype.card {o // allowed false (tailRequest q) o} := by
  let make (a : Sites m → Bool) : Cube (Sites m) := Sum.elim (fun _ => false) a
  have inj : Function.Injective make := fun _ _ h => funext fun i => congrFun h (.inr i)
  have ht : ∀ e v, tailRequest q ≠ some (.inl e,v) := by
    rcases q with _ | ⟨i,v⟩ <;> simp [tailRequest]
  have h := count false (tailRequest q) (fun e v he => False.elim (ht e v he)) make inj
    (fun _ => show ∀ _ : Bool, false = false from fun _ => rfl)
  have card : Fintype.card (Sites m → Bool) = 2^(m+4) * 4 := by
    rw [Fintype.card_fun,Fintype.card_bool]
    exact (congrArg (fun n => 2^n) (Fintype.card_fin (m+6))).trans (pow_add (2 : ℕ) (m+4) 2)
  rw [card] at h
  omega

end QCube.Allocation.SharpBook
