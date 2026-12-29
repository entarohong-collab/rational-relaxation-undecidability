import QReserveSwitch
/-! Reserve pairs with a single active time coefficient. -/
namespace QChart
open QPacket QCube Hamming

variable {L W C J : Type} [Fintype L] [Fintype W] [Fintype C] [DecidableEq L]

namespace Reserved

def prices (D : Tests L W J) (Q : ℤ) (d : Duty L C J) (sw : L → Label C)
    (g : W → ℚ) : Mode L C J → Bit C → ℚ
  | .inl l => fun _ => width Q d l
  | .inr m => pay m (delta D Q d sw g m)

theorem single (D : Tests L W J) (tag : ∀ j, ∃ w, (D.shift j).w w = 1 ∨
    (D.shift j).w w = -1) (Q : ℤ) (hQ : 3 ≤ Q) (d : Duty L C J)
    (sw : L → Label C) (ax : Aux L C → Label C)
    (spec : ∀ l, obey (sw l).val (prescribe d l))
    (same : SameTail ax) (pair : ∀ a b, (ax a).val (.inl b) = false) :
    ∃ F, Valid D F ∧ Reject D Q F sw ax ∧ Low D d F := by
  obtain ⟨g,hg⟩ := choose_lat D tag Q d sw
  let w := prices D Q d sw g
  let F := row D sw ax (depth Q d) w (rate d) g
  have aux (m : (L × C) ⊕ J) (b : Cube C) (r : Bool) (t : L → ℤ) :
      score D F (.inr m) b r t =
      dist (ax (auxType D m)) (pay m (delta D Q d sw g m)) b - 1 +
        (if r then delta D Q d sw g m else 0) + timer (rate d) t := by
    have e : extra D F (.inr m) = delta D Q d sw g m := by
      rcases m with ⟨l,j⟩ | j <;> rfl
    unfold F
    rw [score_row]
    unfold F at e
    rw [e]
    rfl
  have comp (l : L) (b : Cube C) (t : L → ℤ) :
      score D F (.inl l) b false t =
      dist (sw l) (fun _ => width Q d l) b - depth Q d (.inl l) + timer (rate d) t := by
    unfold F
    rw [score_row]
    simp only [Bool.false_eq_true,ite_false,add_zero]
    rfl
  refine ⟨F,⟨coherent_row D sw ax _ _ _ _ same (fun _ _ _ => rfl)
    (fun _ _ _ => rfl), ?_⟩,⟨?_,?_⟩,?_⟩
  · intro m b r t ch hl
    rcases m with l|m
    · rcases ch with rfl|h
      · rcases hl with ⟨_,even,ht⟩|⟨h,_⟩
        · rw [comp]
          rcases ht with rfl|⟨_,z,hz,rfl⟩
          · simpa using gate_ok Q hQ d l (sw l) b even 0 (by decide)
          · rw [timer_one]
            exact gate_ok Q hQ d l (sw l) b even z hz
        · contradiction
      · exact False.elim h
    · have hz : t = 0 := by
        rcases hl with ⟨_,_,e|e⟩|⟨_,e⟩
        · exact e
        · exact False.elim e
        · exact e
      rw [aux,hz,timer_zero,add_zero]
      apply accept_aux _ _ _ (pair _) _ _ ch
      exact hl.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => h.1)
  · intro l z hz
    rw [comp,dist_self,timer_one]
    exact gate_off Q hQ d l z hz
  · intro m
    rw [aux,dist_self,timer_zero]
    norm_num
  · intro m b r t ch key
    rcases m with l|m
    · have h : l ≠ target d := Ne.symm key
      rcases ch with rfl|h0
      · rw [comp,tick]
        have e : width Q d l = 1 := by simp [width,h]
        have f : depth Q d (.inl l) = 1 := by simp [depth,h]
        rw [e,f]
        have u := three_bound (sw l) (fun _ => 1) b (by intros;norm_num) (by intros;norm_num)
        linarith only [u]
      · exact False.elim h0
    · rw [aux,tick]
      exact add_lt_add_left (small_aux m _ _ (pair _) b r ch
        (light D Q hQ d sw spec g hg m r key)) _

end Reserved

theorem build_reserve [Nonempty C] (D : Tests L W J)
    (tag : ∀ j, ∃ w, (D.shift j).w w = 1 ∨ (D.shift j).w w = -1)
    (Q : ℤ) (hQ : 3 ≤ Q) (sw : Duty L C J → L → Label C)
    (ax : Duty L C J → Aux L C → Label C)
    (spec : ∀ d l, obey (sw d l).val (prescribe d l))
    (same : ∀ d, SameTail (ax d)) (pair : ∀ d a b, (ax d a).val (.inl b) = false) :
    ∃ P, Reserve D Q P sw ax := by
  choose P h using fun d => Reserved.single D tag Q hQ d (sw d) (ax d) (spec d) (same d) (pair d)
  exact ⟨P,Reserved.assemble D Q P sw ax h⟩

end QChart
