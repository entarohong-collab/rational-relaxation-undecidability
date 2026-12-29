import QWallOnlyGate

/-! The only positive borrowed bit in an identification layer occurs over a peak. -/
namespace QWall.Projection
open QChart QGrid QCube QPacket

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype J]
  [DecidableEq L] [DecidableEq C] [DecidableEq J]
  {D : Tests L W J} {e : J → W} {z : Ground L W C J}

theorem sync_case (p : Facts D e z) (h : L × C) (act : Active z (sync J h)) :
    ∃ (b : Cube C) (r : Bool), Chart (sync J h) b r ∧ z = point D (sync J h) b r := by
  obtain ⟨ua,off,rr⟩ := active_aux act
  unfold Active at act
  have hr (k : L × C) : z (sel (sync J k)) = if h = k then 1 else 0 := by
    simp [sync] at act ⊢
    simp [act]
  have hs : z (sel (sync J h)) = 1 := by simp [hr]
  obtain ⟨dt0,et0,yp⟩ := no_sign p (fun j => by simp [cal,act,sync])
  have front (u : Bool) : 0 ≤ z (sy h u) ∧ z (sy h u) ≤ 1 := by simpa [hs] using p.privateBit h u
  have back (i : C) : 0 ≤ z (ct i) ∧ z (ct i) ≤ 1 := by simpa [ua] using p.tail i
  have xb : 0 ≤ xpos z h ∧ xpos z h ≤ 1 := by simpa [hs,off] using p.xsize h
  let b : Cube C := Sum.elim (fun u => flag (z (sy h u))) (fun i => flag (z (ct i)))
  let r := flag (xpos z h)
  have rr' : Zval r = xpos z h := read_flag xb
  refine ⟨b, r, ?_, ?_⟩
  · by_cases hx : xpos z h = 0
    · exact .inl (by simp [r,flag,hx])
    have one : xpos z h = 1 := by omega
    have hc (i : C) : z (ct i) = 0 := by
      have eq := p.back h i
      rw [off, ua, one] at eq
      have := back i
      omega
    have ph := p.front h
    rw [one, off, hs] at ph
    have u := front false
    have v := front true
    have cases' : (z (sy h false) = 1 ∧ z (sy h true) = 0) ∨
        (z (sy h false) = 0 ∧ z (sy h true) = 1) := by omega
    right
    rcases cases' with ⟨f,t⟩ | ⟨f,t⟩
    · left
      funext k
      rcases k with (_|_) | c <;> simp [b,peak,flag,f,t,hc]
    · right
      funext k
      rcases k with (_|_) | c <;> simp [b,peak,flag,f,t,hc]
  · funext k
    rcases k with m | ⟨l,i⟩ | ⟨g,u⟩ | c | t | j | w
    · exact act m
    · change z (sw l i) = if h.1 = l ∧ (Sum.inr h.2 : Bit C) = i then Zval r else 0
      rcases i with (_|_) | a
      · simp only [reduceCtorEq, and_false, ↓reduceIte]
        exact trivial_bit _ _ (yp (.inl l)) (rr _)
      · simp only [reduceCtorEq, and_false, ↓reduceIte]
        exact trivial_bit _ _ (p.second l) (off l)
      · by_cases eq : h = (l,a)
        · subst h
          simpa [xpos] using rr'.symm
        · have gone : xpos z (l,a) = 0 := trivial_bit _ _ (p.xsize (l,a)) (by simp [off,hr,eq])
          have no : ¬(h.1 = l ∧ h.2 = a) := fun H => eq (Prod.ext H.1 H.2)
          simpa [xpos,no] using gone
    · change z (sy g u) = if h = g then Zval (b (.inl u)) else 0
      by_cases eq : h = g
      · subst g
        simpa [b] using (read_flag (front u)).symm
      · have gone := trivial_bit _ _ (p.privateBit g u) (by simp [hr,eq])
        simpa [eq] using gone
    · exact (read_flag (back c)).symm
    · exact et0 t
    · exact dt0 j
    · exact trivial_bit _ _ (yp (.inr w)) rfl

end QWall.Projection
