import QWalls

/-! Consequences of the projection inequalities on integer coordinates. -/
namespace QWall.Projection
open QChart QGrid QCube QPacket

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype J]

def flag (v : ℤ) : Bool := decide (v = 1)

theorem read_flag {v : ℤ} (hv : 0 ≤ v ∧ v ≤ 1) : Zval (flag v) = v := by
  have h : v = 0 ∨ v = 1 := by omega
  rcases h with rfl | rfl <;> rfl

abbrev xpos (z : Ground L W C J) (h : L × C) := z (sw h.1 (.inr h.2))

structure Facts (D : Tests L W J) (e : J → W) (z : Ground L W C J) : Prop where
  second : ∀ l, 0 ≤ z (sw l (.inl true)) ∧ z (sw l (.inl true)) ≤ z (sel (.inl l))
  privateBit : ∀ h b, 0 ≤ z (sy h b) ∧ z (sy h b) ≤ z (sel (sync J h))
  tail : ∀ i, 0 ≤ z (ct i) ∧ z (ct i) ≤ U z
  signBit : ∀ j, 0 ≤ z (dt j) ∧ z (dt j) ≤ z (sel (cal L C j))
  common : ∀ b, 0 ≤ z (et b) ∧ z (et b) ≤ Zkind D z b
  xsize : ∀ h, 0 ≤ xpos z h ∧ xpos z h ≤ z (sel (.inl h.1)) + z (sel (sync J h))
  front : ∀ h, xpos z h ≤ z (sel (.inl h.1)) + (z (sy h false) + z (sy h true)) ∧
    xpos z h ≤ z (sel (.inl h.1)) + 2 * z (sel (sync J h)) - (z (sy h false) + z (sy h true))
  back : ∀ h i, xpos z h ≤ z (sel (.inl h.1)) + U z - z (ct i)
  narrow : ∀ h, space z h = 0 → ∀ p, 0 ≤ y z p ∧ y z p ≤ room z p
  tag : ∀ j, tags z = z (dt j) → 0 ≤ eta D e z j ∧ eta D e z j ≤ z (dt j)
  scaled : ∀ j, tags z = z (dt j) → ∀ p, room z p = 0 → y z p = comp D j p * eta D e z j

theorem facts_of_bounds {D : Tests L W J} {e : J → W} {M : ℤ} {z : Ground L W C J}
    (hv : ∀ i, 0 ≤ QWall.val D e M z i) : Facts D e z := by
  have box (k : Slot L C J) : 0 ≤ atBit z k ∧ atBit z k ≤ topBit D z k := by
    have h0 := hv (.inl (k, false))
    have h1 := hv (.inl (k, true))
    exact ⟨h0, sub_nonneg.mp h1⟩
  have both (h : L × C) : xpos z h ≤ z (sel (.inl h.1)) + (z (sy h false) + z (sy h true)) ∧
      xpos z h ≤ z (sel (.inl h.1)) + 2 * z (sel (sync J h)) - (z (sy h false) + z (sy h true)) :=
    ⟨sub_nonneg.mp (hv (.inr (.inl (h, .inr 1)))), sub_nonneg.mp (hv (.inr (.inl (h, .inr 2))))⟩
  refine ⟨fun l => box (.inl l), fun h b => box (.inr (.inl (h,b))),
    fun i => box (.inr (.inr (.inl i))), fun j => box (.inr (.inr (.inr (.inl j)))),
    fun b => box (.inr (.inr (.inr (.inr b)))), ?_, both,
    fun h i => sub_nonneg.mp (hv (.inr (.inl (h, .inl i)))), ?_, ?_, ?_⟩
  · intro h
    have := both h
    exact ⟨hv (.inr (.inl (h, .inr 0))), by omega⟩
  · intro h low p
    have h0 := hv (.inr (.inr (.inl (p,h,false))))
    have h1 := hv (.inr (.inr (.inl (p,h,true))))
    simp [QWall.val, bound, low] at h0 h1
    exact ⟨h0,h1⟩
  · intro j eq
    have h0 := hv (.inr (.inr (.inr (j,none,false))))
    have h1 := hv (.inr (.inr (.inr (j,none,true))))
    simp [QWall.val, bound, eq] at h0 h1
    exact ⟨h0,h1⟩
  · intro j eq p hp
    have h0 := hv (.inr (.inr (.inr (j,some p,false))))
    have h1 := hv (.inr (.inr (.inr (j,some p,true))))
    simp [QWall.val, bound, eq, hp] at h0 h1
    omega

variable [DecidableEq L] [DecidableEq C] [DecidableEq J]

def Active (z : Ground L W C J) (m : Mode L C J) : Prop :=
  ∀ i, z (sel i) = if m = i then 1 else 0

theorem select {D : Tests L W J} {e : J → W} {z : Ground L W C J}
    (p : Facts D e z) (hw : World z) : ∃ m, Active z m := by
  have nn : ∀ m : Mode L C J, 0 ≤ z (sel m) := by
    rintro (l | h | j)
    · exact (p.second l).1.trans (p.second l).2
    · exact (p.privateBit h false).1.trans (p.privateBit h false).2
    · exact (p.signBit j).1.trans (p.signBit j).2
  have positive : ∃ m, 0 < z (sel m) := by
    by_contra! ne
    have h := Finset.sum_nonpos (s := Finset.univ) (fun m _ => ne m)
    rw [hw] at h
    contradiction
  obtain ⟨m, hm⟩ := positive
  unfold World at hw
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hw
  have rest : 0 ≤ ∑ i ∈ Finset.univ.erase m, z (sel i) := Finset.sum_nonneg (fun i _ => nn i)
  refine ⟨m, fun i => ?_⟩
  split
  · next e => subst i; omega
  · next e =>
      have hi : z (sel i) ≤ ∑ k ∈ Finset.univ.erase m, z (sel k) :=
        Finset.single_le_sum (fun k _ => nn k) (Finset.mem_erase.mpr ⟨Ne.symm e, Finset.mem_univ i⟩)
      have := nn i
      omega

end QWall.Projection
