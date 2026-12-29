import QCross
import QAmbient
import QFullChart
import QReduce
import QMap

/-! A lower bound obtained from a single comparison layer at time zero. -/
namespace QGrid
open QChart QCube QPacket

set_option synthInstance.maxSize 1024

/-- Odd parity determines the first bit once the remaining bits are fixed. -/
theorem labels (C : Type) [Fintype C] [DecidableEq C] :
    Fintype.card (Label C) = 2 ^ (Fintype.card C + 1) := by
  let rest : Label C → Bool × (C → Bool) := fun o =>
    (o.val (.inl true), fun c => o.val (.inr c))
  have bij : Function.Bijective rest := by
    constructor
    · intro o p h
      have e : o.val (.inl true) = p.val (.inl true) := congrArg Prod.fst h
      have tail (c : C) : o.val (.inr c) = p.val (.inr c) :=
        congrFun (congrArg Prod.snd h) c
      apply Subtype.ext
      funext z
      rcases z with (_ | _) | c
      · have ho := o.property
        have hp := p.property
        unfold weight at ho hp
        rw [Fintype.sum_sum_type, Fintype.sum_bool] at ho hp
        simp only [e, tail] at ho
        cases a : o.val (.inl false) <;> cases b : p.val (.inl false) <;>
          simp [a,b] at ho hp ⊢ <;> omega
      · exact e
      · exact tail c
    · rintro ⟨d,c⟩
      by_cases h : weight (face false d c) % 2 = 1
      · exact ⟨⟨_,h⟩,rfl⟩
      have hp : weight (face true d c) % 2 = 1 := by
        unfold weight at h ⊢
        rw [Fintype.sum_sum_type, Fintype.sum_bool] at h ⊢
        simp [face] at h ⊢
        omega
      exact ⟨⟨_,hp⟩,rfl⟩
  rw [Fintype.card_congr (Equiv.ofBijective rest bij)]
  simp [pow_succ, mul_comm]

/-- A deficient system could be padded with a row that rejects no vertex. -/
private theorem cube_minimum {C : Type} [Fintype C] [DecidableEq C] {k : ℕ}
    (p : Fin k → ℚ) (a : Fin k → Bit C → ℚ)
    (h : ∀ b : Cube C, (∀ i, 0 ≤ p i + lin (a i) b) ↔ weight b % 2 = 0) :
    Fintype.card (Label C) ≤ k := by
  by_contra! small
  let I := Fin k ⊕ Fin (Fintype.card (Label C) - k)
  let P : I → ℚ := Sum.elim p (fun _ => 0)
  let A : I → Bit C → ℚ := Sum.elim a (fun _ _ => 0)
  have card : Fintype.card I = Fintype.card (Label C) := by
    unfold I
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have keep (i : I) (b : Cube C) (hb : weight b % 2 = 0) :
      0 ≤ P i + lin (A i) b := by
    rcases i with j | j
    · exact (h b).mpr hb j
    · simp [P,A,lin]
  have kill (o : Label C) : ∃ i, P i + lin (A i) o.val < 0 := by
    have bad : ¬∀ i, 0 ≤ p i + lin (a i) o.val := by
      intro ho
      have := (h o.val).mp ho
      rw [o.property] at this
      contradiction
    obtain ⟨i,hi⟩ := not_forall.mp bad
    exact ⟨.inl i,lt_of_not_ge hi⟩
  obtain ⟨σ,hσ⟩ := owners card P A keep kill
  have no := (hσ (.inr ⟨0,by omega⟩)).1
  simp [P,A,lin] at no

variable {L W C J : Type} [Fintype L] [Fintype W] [Fintype C] [Fintype J]
    [DecidableEq L] [DecidableEq W] [DecidableEq C] [DecidableEq J]

/-- The deleted selector does not change the row count forced on this cube. -/
theorem minimum_rows (D : Tests L W J) (l : L) {k : ℕ}
    (f : Fin k → Q21.Form (Dim l W C J))
    (h : ∀ b : Cube C, (∀ i, 0 ≤ Q21.value (f i)
      (dropAt l (point D (.inl l) b false) (0 : L → ℤ))) ↔ weight b % 2 = 0) :
    Fintype.card (Label C) ≤ k := by
  choose P hp using fun i => Deletion.extend l (f i)
  choose F hf using fun i => phys_to_chart D (P i)
  apply cube_minimum (fun i => (F i).base (.inl l)) (fun i => (F i).bit (.inl l))
  intro b
  have evalrow (i : Fin k) :
      Q21.value (f i) (dropAt l (point D (.inl l) b false) (0 : L → ℤ)) =
        (F i).base (.inl l) + lin ((F i).bit (.inl l)) b := by
    rw [hp, Deletion.up_down _ _ _ (world_point D _ _ _)]
    have ht : Deletion.clock l (dropAt l (point D (.inl l) b false) (0 : L → ℤ)) =
        times D (.inl l : Mode L C J) false 0 := by
      funext j
      simp [Deletion.clock, dropAt, times]
    rw [ht, (hf i).2.2]
    simp [score,timer]
  simpa only [evalrow] using h b

end QGrid
