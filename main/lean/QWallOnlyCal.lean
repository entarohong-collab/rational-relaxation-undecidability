import QWallOnlyGate

/-! Each sign layer permits just its prescribed displacement over the second peak. -/
namespace QWall.Projection
open QChart QGrid QCube QPacket

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype J]
  [DecidableEq L] [DecidableEq C] [DecidableEq J]
  {D : Tests L W J} {e : J → W} {z : Ground L W C J}

theorem cal_case (p : Facts D e z) (j : J) (act : Active z (cal L C j)) :
    ∃ (b : Cube C) (r : Bool), Chart (cal L C j) b r ∧ z = point D (cal L C j) b r := by
  obtain ⟨ua,off,rr⟩ := active_aux act
  unfold Active at act
  have offSync (h : L × C) : z (sel (sync J h)) = 0 := by simp [act,sync,cal]
  have d (i : J) : z (sel (cal L C i)) = if j = i then 1 else 0 := by
    rw [act]
    simp [cal]
  have hz : Z z = 1 := by simp [Z,d]
  have kind (s : Bool) : Zkind D z s = if D.kind j = s then 1 else 0 := by
    unfold Zkind
    rw [Finset.sum_eq_single j]
    · simp [d]
    · intro i _ ne
      simp [d,Ne.symm ne]
    · simp
  have fd (i : J) (ne : i ≠ j) : z (dt i) = 0 :=
    trivial_bit _ _ (p.signBit i) (by simp [d,Ne.symm ne])
  have ht : tags z = z (dt j) := by
    unfold tags
    exact Finset.sum_eq_single j (fun i _ ne => fd i ne) (by simp)
  have front : 0 ≤ z (et (D.kind j)) ∧ z (et (D.kind j)) ≤ 1 := by
    simpa [kind] using p.common (D.kind j)
  have priv : 0 ≤ z (dt j) ∧ z (dt j) ≤ 1 := by simpa [d] using p.signBit j
  have back (i : C) : 0 ≤ z (ct i) ∧ z (ct i) ≤ 1 := by simpa [ua] using p.tail i
  have range := p.tag j ht
  have erange : 0 ≤ eta D e z j ∧ eta D e z j ≤ 1 := by omega
  let b : Cube C := face (flag (z (et (D.kind j)))) (flag (z (dt j))) (fun i => flag (z (ct i)))
  let r := flag (eta D e z j)
  have value : Zval r = eta D e z j := read_flag erange
  have scaled (u : Var L W) : y z u = Zval r * comp D j u := by
    rw [value,mul_comm]
    exact p.scaled j ht u (rr u)
  refine ⟨b, r, ?_, ?_⟩
  · by_cases none : eta D e z j = 0
    · exact .inl (by simp [r, flag, none])
    have one : eta D e z j = 1 := by omega
    have d1 : z (dt j) = 1 := by omega
    have nz (h : C ⊕ Bool) : space z h ≠ 0 := by
      intro eq
      have hzero : z (wt (e j)) = 0 := trivial_bit _ _ (p.narrow h eq (.inr (e j))) rfl
      apply none
      simp [eta, hzero]
    have tail0 (i : C) : z (ct i) = 0 := by
      have h := nz (.inl i)
      rw [space,ua] at h
      have := back i
      omega
    have e0 : z (et (D.kind j)) = 0 := by
      have h := nz (.inr true)
      rw [space,hz] at h
      have v := p.common false
      have w := p.common true
      rw [kind] at v w
      cases k : D.kind j <;> simp [k] at v w <;> omega
    right
    change b = peak true
    funext i
    rcases i with (_|_) | c <;> simp [b, face, flag, peak, d1, e0, tail0]
  · funext i
    rcases i with m | ⟨l,u⟩ | ⟨h,u⟩ | c | s | k | w
    · exact act m
    · change z (sw l u) = if u = .inl false then Zval r * (D.shift j).a l else 0
      rcases u with (_|_) | i
      · exact scaled (.inl l)
      · exact trivial_bit _ _ (p.second l) (off l)
      · exact trivial_bit _ _ (p.xsize (l,i)) (by simp [off, offSync])
    · exact trivial_bit _ _ (p.privateBit h u) (offSync h)
    · exact (read_flag (back c)).symm
    · change z (et s) = if D.kind j = s then Zval (b (.inl false)) else 0
      split
      · next he => subst s; exact (read_flag front).symm
      · next he => exact trivial_bit _ _ (p.common s) (by simp [kind,he])
    · change z (dt k) = if j = k then Zval (b (.inl true)) else 0
      split
      · next he => subst k; exact (read_flag priv).symm
      · next he => exact fd k (Ne.symm he)
    · exact scaled (.inr w)

end QWall.Projection
