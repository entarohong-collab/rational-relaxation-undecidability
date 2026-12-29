import QBook
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators

/-! Changing a single bit and permuting labels without moving their tails. -/
namespace QCube.Allocation

variable {C : Type} [Fintype C] [DecidableEq C]

theorem change_parity (b : Cube C) (i : Bit C) :
    weight (flip b i) % 2 ≠ weight b % 2 := by
  let f (c : Cube C) (j : Bit C) : ℕ := if c j then 1 else 0
  have same : ∑ j ∈ Finset.univ.erase i, f (flip b i) j =
      ∑ j ∈ Finset.univ.erase i, f b j := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    simp [f, flip, h]
  change (∑ j, f (flip b i) j) % 2 ≠ (∑ j, f b j) % 2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (f b) (Finset.mem_univ i), same]
  have endBits : f (flip b i) i + f b i = 1 := by
    cases h : b i <;> simp [f, flip, h]
  omega

theorem odd_flip {b : Cube C} (hb : weight b % 2 = 0) (i : Bit C) :
    weight (flip b i) % 2 = 1 := by
  have h := change_parity b i
  omega

def headLabel (s : Bool) : Label C :=
  ⟨peak s, by
    have e : peak s = flip (fun _ => false) (.inl s : Bit C) := by
      funext i
      cases i with
      | inl t => by_cases h : t = s <;> simp [peak, flip, h]
      | inr j => simp [peak, flip]
    rw [e]
    apply odd_flip
    simp [weight]⟩

theorem heads_differ : headLabel (C := C) false ≠ headLabel true := by
  intro h
  have z := congrArg (fun o : Label C => o.val (.inl false)) h
  simp [headLabel, peak] at z

def trail (o : Label C) (i : C) : Bool := o.val (.inr i)

def reversed (o : Label C) : Label C :=
  ⟨flip (flip o.val (.inl false)) (.inl true), by
    have a := change_parity o.val (.inl false)
    have b := change_parity (flip o.val (.inl false)) (.inl true)
    have d := o.property
    omega⟩

@[simp] theorem reversed_tail (o : Label C) : trail (reversed o) = trail o := by
  funext i
  simp [trail, reversed, flip]

@[simp] theorem reversed_front (o : Label C) (i : Bool) :
    (reversed o).val (.inl i) = !(o.val (.inl i)) := by
  cases i <;> simp [reversed, flip]

@[simp] theorem reversed_twice (o : Label C) : reversed (reversed o) = o := by
  apply Subtype.ext
  funext x
  cases x with
  | inl i => simp
  | inr j => exact congrFun ((reversed_tail (reversed o)).trans (reversed_tail o)) j

theorem reversed_peak (s : Bool) : reversed (headLabel (C := C) s) = headLabel (!s) := by
  apply Subtype.ext
  funext x
  cases x with
  | inl i => rw [reversed_front]; cases s <;> cases i <;> rfl
  | inr j => exact congrFun (reversed_tail (headLabel s)) j

/-- Toggle both front bits on the selected tails. -/
def onTails (p : (C → Bool) → Bool) : Equiv.Perm (Label C) :=
  Function.Involutive.toPerm (fun o => if p (trail o) then reversed o else o) <| by
    intro o
    cases e : p (trail o) <;> simp [e]

theorem onTails_apply (p : (C → Bool) → Bool) (o : Label C) :
    onTails p o = if p (trail o) then reversed o else o := rfl

theorem trail_onTails (p : (C → Bool) → Bool) (o : Label C) :
    trail (onTails p o) = trail o := by
  rw [onTails_apply]
  split <;> simp

end QCube.Allocation
