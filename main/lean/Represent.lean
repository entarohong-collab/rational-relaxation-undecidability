import Scheme
import Mathlib.NumberTheory.Dioph

/-! Finite positive arithmetic schemes for unary Diophantine predicates. -/

namespace SwitchLogic

namespace Representation

/-- A leaf stores the successor of its natural input. -/
private inductive Term (α : Type) where
  | var (i : α)
  | one
  | gate (mul : Bool) (a b : Term α)

variable {α : Type}

private def val (z : α → ℕ) : Term α → ℕ
  | .var i => z i + 1
  | .one => 1
  | .gate m a b => «calc» m (val z a) (val z b)

private theorem val_pos (z : α → ℕ) (a : Term α) : 0 < val z a := by
  induction a with
  | var i => exact Nat.succ_pos _
  | one => exact Nat.one_pos
  | gate m a b ha hb =>
    cases m
    · exact Nat.add_pos_left ha _
    · exact Nat.mul_pos ha hb

private def numeral : ℕ → Term α
  | 0 => .one
  | n + 1 => .gate false (numeral n) .one

private theorem val_numeral (z : α → ℕ) (n : ℕ) : val z (numeral n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- Encode an integer polynomial as a difference of two positive terms. -/
private theorem signed_pair {f : (α → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ a b : Term α, ∀ z, f z = (val z a : ℤ) - val z b := by
  induction hf with
  | proj i =>
    refine ⟨.var i, .one, fun z => ?_⟩
    simp [val]
  | const c =>
    refine ⟨numeral c.toNat, numeral (-c).toNat, fun z => ?_⟩
    simp only [val_numeral]
    omega
  | sub _ _ hi hj =>
    obtain ⟨a,b,h⟩ := hi
    obtain ⟨c,d,k⟩ := hj
    refine ⟨.gate false a d, .gate false b c, fun z => ?_⟩
    simp only [h z, k z, val, «calc», Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
    omega
  | mul _ _ hi hj =>
    obtain ⟨a,b,h⟩ := hi
    obtain ⟨c,d,k⟩ := hj
    refine ⟨.gate false (.gate true a c) (.gate true b d),
      .gate false (.gate true a d) (.gate true b c), fun z => ?_⟩
    simp only [h z, k z, val, «calc», Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
      sub_mul, mul_sub]
    omega

private structure Rule (α : Type) where
  left : Term α
  right : Term α
  out : Term α
  mul : Bool

private def Holds (S : Finset (Rule α)) (x : Term α → ℕ) : Prop :=
  ∀ e ∈ S, x e.out = «calc» e.mul (x e.left) (x e.right)

private def readVars (x : Term α → ℕ) : α → ℕ := fun i => x (.var i) - 1

/-- Only finitely many gates are needed, even for an infinite type of leaves. -/
private theorem constraints (a : Term α) :
    ∃ S : Finset (Rule α), (∀ z, Holds S (val z)) ∧
      ∀ x, (∀ t, 0 < x t) → Holds S x → x a = val (readVars x) a := by
  classical
  induction a with
  | var i =>
    refine ⟨∅, fun _ _ h => (Finset.notMem_empty _ h).elim, fun x hx _ => ?_⟩
    change x (.var i) = x (.var i) - 1 + 1
    have := hx (.var i)
    omega
  | one =>
    refine ⟨{⟨.one, .one, .one, true⟩}, ?_, ?_⟩
    · intro z e he
      obtain rfl := Finset.mem_singleton.mp he
      rfl
    · intro x hx ok
      have h : x .one = x .one * x .one := ok _ (Finset.mem_singleton_self _)
      change x .one = 1
      apply Nat.eq_of_mul_eq_mul_left (hx .one)
      rw [Nat.mul_one, ← h]
  | gate m a b ha hb =>
    obtain ⟨A, evalA, readA⟩ := ha
    obtain ⟨B, evalB, readB⟩ := hb
    let e : Rule α := ⟨a, b, .gate m a b, m⟩
    refine ⟨insert e (A ∪ B), ?_, ?_⟩
    · intro z r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rfl
      rcases Finset.mem_union.mp hr with h | h
      · exact evalA z r h
      · exact evalB z r h
    · intro x hx ok
      have pa : Holds A x := fun r h =>
        ok r (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have pb : Holds B x := fun r h =>
        ok r (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hv : x (.gate m a b) = «calc» m (x a) (x b) := ok e (Finset.mem_insert_self _ _)
      rw [hv, readA x hx pa, readB x hx pb]
      rfl

/-- Restrict to the vertices that occur, and extend an assignment by one off them. -/
private theorem restrict (pin : Term α) (S : Finset (Rule α)) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (s : Scheme V E),
      ∀ n, s.Model n ↔ ∃ x : Term α → ℕ, (∀ t, 0 < x t) ∧ x pin = n + 1 ∧ Holds S x := by
  classical
  let U := insert pin (S.image Rule.left ∪ S.image Rule.right ∪ S.image Rule.out)
  have hp : pin ∈ U := Finset.mem_insert_self _ _
  have hl (e : ↥S) : e.val.left ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ e.property)))
  have hr (e : ↥S) : e.val.right ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ e.property)))
  have ho (e : ↥S) : e.val.out ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.property))
  let s : Scheme ↥U ↥S :=
    ⟨⟨pin,hp⟩, fun e => ⟨_,hl e⟩, fun e => ⟨_,hr e⟩, fun e => ⟨_,ho e⟩,
      fun e => e.val.mul⟩
  refine ⟨↥U, ↥S, inferInstance, inferInstance, s, fun n => ?_⟩
  constructor
  · rintro ⟨y, hy, py, eq⟩
    let x : Term α → ℕ := fun t => if h : t ∈ U then y ⟨t,h⟩ else 1
    have onU (t : Term α) (ht : t ∈ U) : x t = y ⟨t,ht⟩ := by simp [x,ht]
    refine ⟨x, ?_, (onU pin hp).trans py, ?_⟩
    · intro t
      unfold x
      split
      · exact hy _
      · exact Nat.one_pos
    · intro r h
      let e : ↥S := ⟨r,h⟩
      rw [onU _ (ho e), onU _ (hl e), onU _ (hr e)]
      exact eq e
  · rintro ⟨x, hx, px, eq⟩
    exact ⟨fun t => x t.val, fun t => hx t.val, px, fun e => eq _ e.property⟩

/-- The final gate enforces equality of the two terms by multiplying by one. -/
private theorem encode (pin : α) (f : Poly α) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (s : Scheme V E),
      ∀ n, s.Model n ↔ ∃ z, z pin = n ∧ f z = 0 := by
  classical
  obtain ⟨a,b,ab⟩ := signed_pair f.isPoly
  obtain ⟨A,evalA,readA⟩ := constraints a
  obtain ⟨B,evalB,readB⟩ := constraints b
  obtain ⟨C,evalC,readC⟩ := constraints (Term.one : Term α)
  let eq : Rule α := ⟨a,.one,b,true⟩
  let S := insert eq (A ∪ B ∪ C)
  obtain ⟨V,E,iV,iE,s,hs⟩ := restrict (.var pin) S
  refine ⟨V,E,iV,iE,s,fun n => ?_⟩
  rw [hs]
  constructor
  · rintro ⟨x,hx,px,ok⟩
    have ha := readA x hx (fun e he => ok e
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ he))))
    have hb := readB x hx (fun e he => ok e
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ he))))
    have hc := readC x hx (fun e he =>
      ok e (Finset.mem_insert_of_mem (Finset.mem_union_right _ he)))
    have e : x b = x a * x .one := ok eq (Finset.mem_insert_self _ _)
    change x .one = 1 at hc
    rw [hc, Nat.mul_one] at e
    refine ⟨readVars x, by simp [readVars, px], ?_⟩
    rw [ab, ← ha, ← hb, e, sub_self]
  · rintro ⟨z,hpin,hz⟩
    refine ⟨val z, val_pos z, by simp [val, hpin], ?_⟩
    intro e h
    rcases Finset.mem_insert.mp h with rfl | h
    · change val z b = val z a * 1
      rw [ab] at hz
      omega
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact evalA z e h
      · exact evalB z e h
    · exact evalC z e h

end Representation

open Representation in
theorem scheme_of_dioph (P : ℕ → Prop) (h : Dioph {x : Fin 1 → ℕ | P (x 0)}) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (s : Scheme V E),
      ∀ n, s.Model n ↔ P n := by
  obtain ⟨β,f,hf⟩ := h
  obtain ⟨V,E,iV,iE,s,hs⟩ := encode (Sum.inl 0) f
  refine ⟨V,E,iV,iE,s,fun n => ?_⟩
  rw [hs]
  constructor
  · rintro ⟨z,hpin,hz⟩
    rw [← hpin]
    apply (hf (fun i => z (.inl i))).mpr
    refine ⟨fun j => z (.inr j), ?_⟩
    have he : Sum.elim (fun i => z (.inl i)) (fun j => z (.inr j)) = z := by
      funext i
      cases i <;> rfl
    rw [he]
    exact hz
  · intro hp
    obtain ⟨t,ht⟩ := (hf (fun _ => n)).mp hp
    exact ⟨Sum.elim (fun _ => n) t, rfl, ht⟩

end SwitchLogic
