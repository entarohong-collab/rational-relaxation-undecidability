import QRequests
import Mathlib.Tactic.FinCases

/-! The extra inequality assigned to a label is zero along its entire marked fiber. -/
namespace QWall
open QChart QGrid QCube QPacket

variable {L W C J : Type} [DecidableEq L] [DecidableEq C] [DecidableEq J]
  [Fintype L] [Fintype C] [Fintype J]

omit [Fintype L] [Fintype C] [Fintype J] in
private theorem mark_var (D : Tests L W J) (l : L) (b : Cube C) (p : Var L W)
    (t : Bool) (hm : obey b (onVar p l t)) :
    bound (y (point D (.inl l) b false) p) (room (point D (.inl l) b false) p) t = 0 := by
  rcases p with k|w
  · by_cases hk : k = l
    · subst k
      have hh := hm (.inl false) t (by simp [onVar])
      cases t <;> simp [bound,room,y,point,hh,Zval]
    · cases t <;> simp [bound,room,y,point,ne_comm.mp hk]
  · cases t <;> simp [bound,room,y,point]

private theorem mark_gate (D : Tests L W J) (e : J → W) (M : ℤ)
    (i : Caps L W C J) (l : L) (b : Cube C) (hm : obey b (askGate i l)) :
    val D e M (point D (.inl l) b false) i = 0 := by
  rcases i with ⟨k,t⟩|⟨⟨l',j⟩,q⟩|⟨p,h,t⟩|⟨j,q,t⟩
  · rcases k with l'|⟨h,u⟩|c|j|s
    · by_cases hh : l' = l
      · subst l'
        have hv := hm (.inl true) t (by simp [askGate])
        cases t <;> simp [val,atBit,topBit,bound,point,hv,Zval]
      · cases t <;> simp [val,atBit,topBit,bound,point,ne_comm.mp hh]
    all_goals cases t <;> simp [val,atBit,topBit,bound,point]
  · by_cases hh : l' = l
    · subst l'
      rcases q with c|u
      · have hv := hm (.inr j) true (by simp [askGate])
        simp [val,xcost,point,hv,Zval]
      · have hv := hm (.inr j) (decide (u ≠ 0)) (by simp [askGate])
        fin_cases u <;> simp [val,xcost,point,hv,Zval]
    · rcases q with c|u
      · simp [val,xcost,point,ne_comm.mp hh]
      · fin_cases u <;> simp [val,xcost,point,ne_comm.mp hh]
  · rw [val,mark_var D l b p t hm]
    rcases h with c|(_|_) <;> simp [space,point]
  · cases q with
    | none => cases t <;> simp [val,bound,eta,point]
    | some p => simp [val,eta,point,mark_var D l b p t hm]

private theorem mark_aux (D : Tests L W J) (e : J → W) (M : ℤ)
    (i : Caps L W C J) (a : (L × C) ⊕ J) (b : Cube C)
    (ht : obey (fun j => b (.inr j)) (askTail i))
    (hp : ∀ u, b (.inl u) = askPair i) :
    val D e M (point D (.inr a) b false) i = 0 := by
  rcases i with ⟨k,t⟩|⟨⟨l,j⟩,q⟩|⟨p,h,t⟩|⟨j,q,t⟩
  · change ∀ u, b (.inl u) = t at hp
    rcases k with l|⟨h,u⟩|c|j|v
    · cases a <;> cases t <;> simp [val,atBit,topBit,bound,point]
    · cases a <;> cases t <;> simp [val,atBit,topBit,bound,point,hp,Zval]
    · have hc := ht c t rfl
      cases a <;> cases t <;> simp [val,atBit,topBit,bound,point,hc,Zval]
    · cases a <;> cases t <;> simp [val,atBit,topBit,bound,point,hp,Zval]
    · cases a <;> cases t <;> simp [val,atBit,topBit,bound,point,hp,Zval]
  · rcases q with c|u
    · have hc := ht c true rfl
      cases a <;> simp [val,xcost,point,hc,Zval]
    · change ∀ v, b (.inl v) = decide (u = 2) at hp
      fin_cases u <;> cases a <;> simp [val,xcost,point,hp,Zval]
      split <;> decide
  · have hs : space (point D (.inr a) b false) h = 0 := by
      rcases h with c|u
      · have hc := ht c true rfl
        cases a <;> simp [space,point,hc,Zval]
      · change ∀ v, b (.inl v) = u at hp
        rcases a with k|j
        · cases u <;> simp [space,point]
        · cases u <;> cases hj : D.kind j <;> simp [space,point,hp,Zval,hj]
    rw [val,hs,mul_zero,add_zero]
    cases p <;> cases a <;> cases t <;> simp [y,room,bound,point,Zval]
  · change ∀ v, b (.inl v) = false at hp
    rcases q with _|(_|_) <;> cases t <;> cases a <;>
      simp [val,bound,y,room,eta,point,hp,Zval]

theorem tight (D : Tests L W J) (e : J → W) (M : ℤ)
    (i : Caps L W C J) (m : Mode L C J) (b : Cube C)
    (hm : Marks D (wishes L W C J) i m b) :
    val D e M (point D m b false) i = 0 := by
  rcases m with l | a
  · exact mark_gate D e M i l b hm
  · exact mark_aux D e M i a b hm.1 hm.2

end QWall

