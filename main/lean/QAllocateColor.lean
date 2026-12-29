import QAllocateCode

/-! A pair of colors survives at every even vertex. -/
namespace QCube.Allocation

variable {m : ℕ}

def slot (i : Fin 4) : Sites m := ⟨i.val, by omega⟩

theorem slot_inj : Function.Injective (slot (m := m)) := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Sites m => x.val) h)

def neighbor (b : Cube (Sites m)) (i : Fin 4) : Cube (Sites m) :=
  flip b (.inr (slot i))

theorem at_slot (b : Cube (Sites m)) (i j : Fin 4) :
    neighbor b i (.inr (slot j)) =
      if j = i then !(b (.inr (slot j))) else b (.inr (slot j)) := by
  simp [neighbor, flip, slot_inj.eq_iff]

def color (b : Cube (Sites m)) : Bool :=
  b (.inr (slot 0)) ^^ b (.inr (slot 1))

/-- Of two different coordinate flips at most one gives a constant prefix. -/
theorem off_diagonal (b : Cube (Sites m)) (i j k : Fin 4)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    ¬ uniform (neighbor b i) ∨ ¬ uniform (neighbor b j) := by
  by_cases hi : uniform (neighbor b i)
  · right
    intro hj
    have h := hi (slot i) (slot k) i.isLt k.isLt
    have h' := hj (slot i) (slot k) i.isLt k.isLt
    simp [at_slot, ij, ki, kj] at h h'
    rw [h'] at h
    exact (Bool.not_eq_self _).mp h.symm
  · exact .inl hi

theorem both_colors (b : Cube (Sites m)) (hb : weight b % 2 = 0) (v : Bool) :
    ∃ o : Label (Sites m), ¬ uniform o.val ∧ color o.val = v ∧ nextTo b o := by
  suffices ∃ i, ¬ uniform (neighbor b i) ∧ color (neighbor b i) = v by
    obtain ⟨i, hi, cv⟩ := this
    exact ⟨⟨neighbor b i, odd_flip hb _⟩, hi, cv, .inr (slot i), rfl⟩
  by_cases same : color b = v
  · rcases off_diagonal b 2 3 0 (by decide) (by decide) (by decide) with h | h
    · exact ⟨2, h, by simpa [color, at_slot] using same⟩
    · exact ⟨3, h, by simpa [color, at_slot] using same⟩
  · have diff := Bool.eq_not_of_ne (Ne.symm same)
    rw [diff]
    rcases off_diagonal b 0 1 2 (by decide) (by decide) (by decide) with h | h
    · refine ⟨0, h, ?_⟩
      simp [color, at_slot]
    · refine ⟨1, h, ?_⟩
      simp [color, at_slot]

end QCube.Allocation
