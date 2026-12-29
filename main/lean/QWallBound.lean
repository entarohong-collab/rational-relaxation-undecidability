import QWalls
import Mathlib.Tactic.Positivity

/-! An explicit linear bound in the maximum violation of the projection inequalities. -/
namespace QWall
open QGrid QChart QCube QPacket

private theorem total_le {I : Type} [Fintype I] (f : I → ℤ)
    (a : ℤ) (h : ∀ i, f i ≤ a) : (∑ i, f i) ≤ (Fintype.card I : ℤ) * a := by
  have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa [nsmul_eq_mul] using u

private theorem mass_le {I : Type} [Fintype I] (f : I → ℤ) (N : ℤ)
    (hN : 1 ≤ N) (total : (∑ i, f i) = 1) (lo : ∀ i, -2*N ≤ f i) (i : I) :
    f i ≤ (2 + 2 * (Fintype.card I : ℤ)) * N := by
  have u := Finset.single_le_sum (f := fun j => f j + 2*N)
    (fun j _ => by linarith only [lo j]) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib,total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at u
  linarith only [u,hN]

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype J]

/-- Only the mass, the individual bit bounds, two tail inequalities and
the bounds using the sum of the private tags enter this estimate. -/
theorem bounded (D : Tests L W J) (e : J → W) (M : ℤ) (hm : 0 ≤ M) :
    ∃ K : ℤ, 0 ≤ K ∧ ∀ (z : Ground L W C J) (N : ℤ), World z → 1 ≤ N →
    (∀ i, -N ≤ val D e M z i) → ∀ x, |z x| ≤ K * N := by
  let A : ℤ := 2 + 2 * (Fintype.card (Mode L C J) : ℤ)
  let B : ℤ := Fintype.card ((L × C) ⊕ J)
  let H : ℤ := Fintype.card J
  let R := 1 + (1 + B + H) * A
  have a2 : 2 ≤ A := by unfold A; omega
  have a0 : 0 ≤ A := by omega
  have b0 : 0 ≤ B := by unfold B; positivity
  have h0 : 0 ≤ H := by unfold H; positivity
  have ba := mul_nonneg b0 a0
  have ha := mul_nonneg h0 a0
  have ar : A + 1 ≤ R := by unfold R; linarith only [ba,ha]
  have br : B*A + 1 ≤ R := by unfold R; linarith only [a0,ha]
  have hr : H*A + 1 ≤ R := by unfold R; linarith only [a0,ba]
  have r0 : 0 ≤ R := by omega
  refine ⟨(4+M*H)*R, by positivity, ?_⟩
  intro z N w hN rows
  have n0 : 0 ≤ N := by omega
  have ar' := mul_le_mul_of_nonneg_right ar n0
  have br' := mul_le_mul_of_nonneg_right br n0
  have hr' := mul_le_mul_of_nonneg_right hr n0
  have a2' := mul_le_mul_of_nonneg_right a2 n0
  have rn : 2*N ≤ R*N := by linarith only [ar',a2',hN]
  have rn0 : 0 ≤ R*N := by positivity
  have an0 : 0 ≤ A*N := by positivity
  have lo (s : Slot L C J) : -N ≤ atBit z s := rows (.inl (s,false))
  have up (s : Slot L C J) : -N ≤ topBit D z s - atBit z s := rows (.inl (s,true))
  have floorSlot (s : Slot L C J) : -2*N ≤ topBit D z s := by
    linarith only [lo s,up s]
  have floorSel (m : Mode L C J) : -2*N ≤ z (sel m) := by
    rcases m with l | h | j
    · exact floorSlot (.inl l)
    · exact floorSlot (.inr (.inl (h,false)))
    · exact floorSlot (.inr (.inr (.inr (.inl j))))
  have capSel (m : Mode L C J) : z (sel m) ≤ A*N :=
    mass_le (fun k => z (sel k)) N hN w floorSel m
  have capTop (s : Slot L C J) : topBit D z s + N ≤ R*N := by
    rcases s with l | ⟨h,b⟩ | c | j | u
    · change z (sel (.inl l)) + N ≤ R*N
      linarith only [ar',capSel (.inl l)]
    · change z (sel (sync J h)) + N ≤ R*N
      linarith only [ar',capSel (sync J h)]
    · have h : U z ≤ B*(A*N) := total_le (fun i => z (sel (.inr i))) _
        (fun i => capSel (.inr i))
      change U z + N ≤ R*N
      linarith only [br',h]
    · change z (sel (cal L C j)) + N ≤ R*N
      linarith only [ar',capSel (cal L C j)]
    · have h : Zkind D z u ≤ H*(A*N) := by
        unfold Zkind
        apply total_le
        intro i
        split
        · exact capSel (cal L C i)
        · exact an0
      change Zkind D z u + N ≤ R*N
      linarith only [hr',h]
  have capBit (s : Slot L C J) : atBit z s ≤ R*N := by linarith only [capTop s,up s]
  have capTag : tags z ≤ H*(R*N) := total_le (fun j => z (dt j)) _
    (fun j => capBit (.inr (.inr (.inr (.inl j)))))
  have capRoom (v : Var L W) : room z v ≤ R*N := by
    rcases v with l|u
    · change z (sel (.inl l)) ≤ R*N
      linarith only [ar',capSel (.inl l),hN]
    · exact rn0
  have price := mul_le_mul_of_nonneg_left capTag hm
  have free : 0 ≤ M*(H*(R*N)) := by positivity
  have capY (v : Var L W) : |y z v| ≤ (4+M*H)*R*N := by
    have low : -N ≤ y z v + M * tags z := rows (.inr (.inr (.inl (v,.inr false,false))))
    have high : -N ≤ room z v - y z v + M * tags z :=
      rows (.inr (.inr (.inl (v,.inr false,true))))
    exact abs_le.mpr ⟨by linarith only [rn,hN,low,price],
      by linarith only [rn,hN,high,price,capRoom v]⟩
  have short : R*N ≤ (4+M*H)*R*N := by linarith only [rn0,free]
  have slot (s : Slot L C J) : |atBit z s| ≤ (4+M*H)*R*N := by
    apply le_trans _ short
    exact abs_le.mpr ⟨by linarith only [lo s,rn,hN],capBit s⟩
  intro x
  rcases x with m | ⟨l, (_|_)|c⟩ | ⟨h,b⟩ | c | b | j | u
  · apply le_trans _ short
    exact abs_le.mpr ⟨by linarith only [floorSel m,rn],by linarith only [capSel m,ar',hN]⟩
  · exact capY (.inl l)
  · exact slot (.inl l)
  · have low : -N ≤ z (sw l (.inr c)) := rows (.inr (.inl ((l,c),.inr 0)))
    have high : -N ≤ z (sel (.inl l)) + (z (sy (l,c) false) + z (sy (l,c) true)) -
        z (sw l (.inr c)) := rows (.inr (.inl ((l,c),.inr 1)))
    have symax (b : Bool) : z (sy (l,c) b) ≤ R*N := capBit (.inr (.inl ((l,c),b)))
    exact abs_le.mpr ⟨by linarith only [low,rn,short,hN],
      by linarith only [high,symax true,symax false,capSel (.inl l),ar',rn0,free]⟩
  · exact slot (.inr (.inl (h,b)))
  · exact slot (.inr (.inr (.inl c)))
  · exact slot (.inr (.inr (.inr (.inr b))))
  · exact slot (.inr (.inr (.inr (.inl j))))
  · exact capY (.inr u)

end QWall
