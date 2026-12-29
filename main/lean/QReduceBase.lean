import QAmbient
import QFullChart
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Integral inverse to selector deletion, with arbitrary prescribed selector total. -/
namespace QGrid.Deletion
open QChart QCube QPacket

set_option synthInstance.maxSize 256

variable {L W C J : Type}

def clock (l : L) (x : Dim l W C J → ℤ) : L → ℤ := fun j => x (.inr j)

variable [DecidableEq L] [DecidableEq W] [DecidableEq C] [DecidableEq J]

def stem (l : L) (x : Dim l W C J → ℤ) (o : Ix L W C J) : ℤ :=
  if h : o = sel (.inl l) then 0 else x (.inl ⟨o, h⟩)

variable [Fintype L] [Fintype C] [Fintype J]

def up (l : L) (x : Dim l W C J → ℤ) (q : ℤ) (o : Ix L W C J) : ℤ :=
  stem l x o + if o = sel (.inl l) then q - ∑ m, stem l x (sel m) else 0

theorem up_sum (l : L) (x : Dim l W C J → ℤ) (q : ℤ) :
    (∑ m, up l x q (sel m)) = q := by
  simp only [up, sel, Finset.sum_add_distrib, Sum.inl.injEq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

theorem up_other (l : L) (x : Dim l W C J → ℤ) (q : ℤ) (o : Ix L W C J)
    (h : o ≠ sel (.inl l)) : up l x q o = x (.inl ⟨o, h⟩) := by
  simp [up, stem, h]

theorem up_add (l : L) (x y : Dim l W C J → ℤ) (a b : ℤ) :
    up l (x + y) (a + b) = up l x a + up l y b := by
  have aux (i : Ix L W C J) : stem l (x + y) i = stem l x i + stem l y i := by
    unfold stem
    split <;> simp
  funext i
  simp only [Pi.add_apply, up, aux, Finset.sum_add_distrib]
  split <;> ring

theorem up_zero (l : L) : up (W := W) (C := C) (J := J) l 0 0 = 0 := by
  funext i
  have aux (o : Ix L W C J) : stem l 0 o = 0 := by
    unfold stem
    split <;> rfl
  simp [up, aux]

theorem down_up (l : L) (x : Dim l W C J → ℤ) (q : ℤ) :
    dropAt l (up l x q) (clock l x) = x := by
  funext o
  rcases o with ⟨i, hi⟩ | j
  · exact up_other l x q i hi
  · rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq C] [DecidableEq J] in
theorem total_unique {A : Type} [AddCommGroup A] (l : L) (f g : Ix L W C J → A)
    (total : ∑ m, f (sel m) = ∑ m, g (sel m))
    (off : ∀ o, o ≠ sel (.inl l) → f o = g o) : ∀ i, f i = g i := by
  classical
  intro i
  by_cases h : i = sel (.inl l)
  · subst i
    have dz : ∑ m, (f (sel m) - g (sel m)) = 0 := by
      rw [Finset.sum_sub_distrib, total, sub_self]
    rw [Finset.sum_eq_single (.inl l : Mode L C J)] at dz
    · exact sub_eq_zero.mp dz
    · intro m _ ne
      exact sub_eq_zero.mpr (off _ (fun e => ne (Sum.inl.inj e)))
    · simp
  · exact off i h

theorem up_down (l : L) (z : Ground L W C J) (t : L → ℤ) (hw : World z) :
    up l (dropAt l z t) 1 = z :=
  funext (total_unique l _ _ ((up_sum l (dropAt l z t) 1).trans hw.symm)
    (fun i hi => up_other l (dropAt l z t) 1 i hi))

omit [DecidableEq W] in
theorem x_world (D : Tests L W J) (z : Ground L W C J) (t : L → ℤ)
    (hx : X D z t) : World z := by
  obtain ⟨m, b, r, u, _, _, rfl, _⟩ := hx
  exact world_point D m b r

theorem reduced_iff (D : Tests L W J) (l : L) (x : Dim l W C J → ℤ) :
    x ∈ Reduced D l C ↔ X D (up l x 1) (clock l x) := by
  constructor
  · rintro ⟨z, t, hx, rfl⟩
    rw [up_down l z t (x_world D z t hx)]
    exact hx
  · exact fun hx => ⟨_, _, hx, (down_up l x 1).symm⟩

end QGrid.Deletion
