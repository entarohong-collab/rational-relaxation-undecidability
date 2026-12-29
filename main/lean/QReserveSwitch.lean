import QReservePay

/-! Comparisons and cancellation at a designated calibration. -/
namespace QChart.Reserved
open QCube QPacket Hamming

variable {L W C J : Type} [Fintype C] [DecidableEq L]

def rate (d : Duty L C J) (l : L) : ℚ :=
  if l = target d then signed d else 0

def width (Q : ℤ) (d : Duty L C J) (l : L) : ℚ :=
  if l = target d then ((Q : ℚ)+3)*speed C else 1

def depth (Q : ℤ) (d : Duty L C J) : Mode L C J → ℚ
  | .inl l => if l = target d then ((Q : ℚ)+1)*speed C else 1
  | .inr _ => 1

theorem bounds (Q : ℤ) (hQ : 3 ≤ Q) (d : Duty L C J) (l : L) :
    0 < depth Q d (.inl l) ∧ |rate d l| * (Q : ℚ) < depth Q d (.inl l) ∧
      depth Q d (.inl l) + 2 * |rate d l| = width Q d l := by
  have s := speed_pos C
  have q : (3:ℚ) ≤ Q := by exact_mod_cast hQ
  have h : |signed d| = speed C := by
    unfold signed
    split <;> simp [abs_of_pos s]
  by_cases e : l = target d
  · simp only [depth,width,rate,e,ite_true,h]
    exact ⟨mul_pos (by linarith) s,by linarith,by ring⟩
  · simp [depth,width,rate,e]

private theorem zbound (x : ℚ) (z Q : ℤ) (h : |z| ≤ Q) : |x * (z:ℚ)| ≤ |x| * (Q:ℚ) := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (abs_nonneg x)

theorem gate_ok (Q : ℤ) (hQ : 3 ≤ Q) (d : Duty L C J) (l : L) (o : Label C)
    (b : Cube C) (even : weight b % 2 = 0) (z : ℤ) (hz : |z| ≤ 2) :
    0 ≤ dist o (fun _ => width Q d l) b - depth Q d (.inl l) + rate d l * z := by
  obtain ⟨h,_,e⟩ := bounds Q hQ d l
  have hw : 0 ≤ width Q d l := by rw [← e]; positivity
  have ha := dist_even o (fun _ => width Q d l) b even _ hw (fun _ => le_rfl)
  have hb := (abs_le.mp (zbound (rate d l) z 2 hz)).1
  norm_num at hb
  linarith only [ha,hb,e]

theorem gate_off (Q : ℤ) (hQ : 3 ≤ Q) (d : Duty L C J) (l : L)
    (z : ℤ) (hz : |z| ≤ Q) : 0 - depth Q d (.inl l) + rate d l * z < 0 := by
  linarith only [(bounds Q hQ d l).2.1,(abs_le.mp (zbound (rate d l) z Q hz)).2]

variable [Fintype L] [Fintype W]

theorem tick (d : Duty L C J) (t : L → ℤ) :
    timer (rate d) t = signed d * (t (target d) : ℚ) := by
  unfold timer
  rw [Finset.sum_eq_single (target d)]
  · simp [rate]
  · intro i _ h
    simp [rate,h]
  · simp

def delta (D : Tests L W J) (Q : ℤ) (d : Duty L C J) (sw : L → Label C)
    (g : W → ℚ) : ((L × C) ⊕ J) → ℚ
  | .inl (l,j) => coeff (sw l) (fun _ => width Q d l) (.inr j)
  | .inr j => QPacket.dot
      ⟨fun l => coeff (sw l) (fun _ => width Q d l) (.inl false),rate d,g⟩ (D.shift j)

theorem choose_lat (D : Tests L W J) (tag : ∀ j, ∃ w, (D.shift j).w w = 1 ∨
    (D.shift j).w w = -1) (Q : ℤ) (d : Duty L C J) (sw : L → Label C) :
    ∃ g : W → ℚ, ∀ j, d.1 = .inr (j,target d) → delta D Q d sw g (.inr j) = 0 := by
  rcases d with ⟨p|⟨j,l⟩,s⟩
  · exact ⟨0,fun j h => by contradiction⟩
  · let d : Duty L C J := (.inr (j,l),s)
    let a := fun l => coeff (sw l) (fun _ => width Q d l) (.inl false)
    obtain ⟨g,hg⟩ := cancel D tag j
      ((∑ i, a i * ((D.shift j).a i : ℚ)) + (∑ i, rate d i * ((D.shift j).t i : ℚ)))
    refine ⟨g, ?_⟩
    intro k h
    have e : j = k := (Prod.mk.inj (Sum.inr.inj h)).1
    subst k
    change (∑ i, a i * ((D.shift j).a i : ℚ)) + (∑ i, rate d i * ((D.shift j).t i : ℚ)) +
      (∑ i, g i * ((D.shift j).w i : ℚ)) = 0
    rw [hg,add_neg_cancel]

theorem light (D : Tests L W J) (Q : ℤ) (hQ : 3 ≤ Q) (d : Duty L C J) (sw : L → Label C)
    (spec : ∀ l, obey (sw l).val (prescribe d l)) (g : W → ℚ)
    (lat : ∀ j, d.1 = .inr (j,target d) → delta D Q d sw g (.inr j) = 0)
    (m : (L × C) ⊕ J) (r : Bool) (use : selected d r (.inr m)) :
    if r then delta D Q d sw g m ≤ 1 else -1 ≤ delta D Q d sw g m := by
  rcases m with ⟨l,j⟩ | j
  · rcases use with ne | eq
    · have h : l ≠ target d := Ne.symm ne
      simp only [delta,coeff,width,h,ite_false]
      split_ifs <;> norm_num
    · have e : (sw l).val (.inr j) = r :=
        spec l _ _ (by simp [prescribe,eq])
      obtain ⟨a,_,b⟩ := bounds Q hQ d l
      have hw : 0 ≤ width Q d l := by rw [← b]; positivity
      simp only [delta,coeff,e]
      cases r <;> simp <;> linarith
  · rw [lat j use]
    split <;> norm_num

end QChart.Reserved
