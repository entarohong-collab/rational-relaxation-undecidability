import QHullBits

/-! Lattice convexity before projecting away a selector. -/
namespace QGrid
open QChart QCube QPacket Mixture

variable {L W C J : Type} [Fintype C] [DecidableEq L] [DecidableEq C] [DecidableEq J]

theorem hull_unconditional (D : Tests L W J) {I : Type} [Fintype I]
    (z : I → Ground L W C J) (t : I → L → ℤ)
    (hx : ∀ i, X D (z i) (t i)) (p : I → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (a : Ground L W C J) (b : L → ℤ)
    (ha : ∀ o, (a o : ℝ) = ∑ i, p i * (z i o : ℝ))
    (hb : ∀ l, (b l : ℝ) = ∑ i, p i * (t i l : ℝ)) : X D a b := by
  have positive : ∃ i, 0 < p i := by
    by_contra! h
    have hz : ∀ i, p i = 0 := fun i => le_antisymm (h i) (hn i)
    simp [hz] at hs
  obtain ⟨j,hj⟩ := positive
  unfold X at hx
  choose m c r u ch ls pos tim using hx
  have layers (i : I) (hi : 0 < p i) : m i = m j := by
    have bb (k : I) (_ : 0 < p k) :
        0 ≤ z k (sel (m j)) ∧ z k (sel (m j)) ≤ 1 := by
      rw [pos]
      simp only [point]
      split <;> decide
    have e := (binary hn hs (ha (sel (m j))) bb i hi).trans
      (binary hn hs (ha (sel (m j))) bb j hj).symm
    simpa [pos,sel,point] using e
  have cube (i : I) (hi : 0 < p i) : c i = c j := by
    funext v
    let o := address D (m j) v
    have readbit (k : I) (hk : 0 < p k) : z k o = Zval (c k v) := by
      rw [pos,layers k hk]
      exact at_bit D (m j) (c k) (r k) v
    have bb (k : I) (hk : 0 < p k) : 0 ≤ z k o ∧ z k o ≤ 1 := by
      rw [readbit k hk]
      cases c k v <;> decide
    have e := (binary hn hs (ha o) bb i hi).trans (binary hn hs (ha o) bb j hj).symm
    rw [readbit i hi,readbit j hj] at e
    cases hc : c i v <;> cases hd : c j v <;> simp [hc,hd,Zval] at e ⊢
  have flags (i : I) (hi : 0 < p i) : r i = r j := by
    rw [flag _ _ _ _ (ch i) (ls i),flag _ _ _ _ (ch j) (ls j),cube i hi]
  have body : a = point D (m j) (c j) (r j) := by
    funext o
    apply fixed hn hs (ha o)
    intro i hi
    rw [pos, layers i hi, cube i hi,flags i hi]
  have permitted (i : I) (hi : 0 < p i) : Listed (m j) (c j) (r j) (u i) := by
    simpa only [layers i hi,cube i hi,flags i hi] using ls i
  have repr (i : I) (hi : 0 < p i) : t i = times D (m j) (r j) (u i) := by
    rw [tim,layers i hi,flags i hi]
  by_cases allzero : ∀ i, 0 < p i → u i = 0
  · refine ⟨m j,c j,r j,0,ch j,?_,body,?_⟩
    · rw [← allzero j hj]
      exact ls j
    · funext l
      apply fixed hn hs (hb l)
      intro i hi
      rw [repr i hi,allzero i hi]
  push Not at allzero
  obtain ⟨k,hk,nz⟩ := allzero
  obtain ⟨r0,even,th⟩ : r j = false ∧ weight (c j) % 2 = 0 ∧ Thick (m j) (c j) (u k) := by
    rcases permitted k hk with ⟨h,e,z0|th⟩|⟨_,z0⟩
    · exact (nz z0).elim
    · exact ⟨h,e,th⟩
    · exact (nz z0).elim
  rcases em : m j with l|other
  case inr => rw [em] at th; exact False.elim th
  rw [em] at th
  have times_eq (i : I) (hi : 0 < p i) :
      ∃ x : ℤ, |x| ≤ 2 ∧ t i = Pi.single l x := by
    have ok := permitted i hi
    have eq := repr i hi
    rw [em] at eq ok
    have tu : t i = u i := by
      funext k
      rw [eq]
      simp [times]
    rw [tu]
    rcases ok with ⟨_,_,z0|⟨_,x,hx,e⟩⟩|⟨_,z0⟩
    · exact ⟨0,by decide,by simp [z0]⟩
    · exact ⟨x,hx,e⟩
    · exact ⟨0,by decide,by simp [z0]⟩
  have hseg : |b l| ≤ 2 := by
    apply abs_le.mpr
    apply box hn hs (hb l)
    intro i hi
    obtain ⟨x,hx,eq⟩ := times_eq i hi
    rw [eq,Pi.single_eq_same]
    exact abs_le.mp hx
  have hsupp : b = Pi.single l (b l) := by
    funext o
    by_cases h : o = l
    · subst o
      rw [Pi.single_eq_same]
    rw [Pi.single_eq_of_ne h]
    apply fixed hn hs (hb o)
    intro i hi
    obtain ⟨x,_,eq⟩ := times_eq i hi
    rw [eq,Pi.single_eq_of_ne h]
  refine ⟨m j,c j,r j,b,ch j,.inl ⟨r0,even,.inr ?_⟩,body,?_⟩
  · rw [em]
    exact ⟨th.1,b l,hseg,hsupp⟩
  · funext o
    simp [em,times]

theorem hull [Fintype L] [Fintype W] (D : Tests L W J) (_good : Good D) {I : Type} [Fintype I]
    (z : I → Ground L W C J) (t : I → L → ℤ)
    (hx : ∀ i, X D (z i) (t i)) (p : I → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (a : Ground L W C J) (b : L → ℤ)
    (ha : ∀ o, (a o : ℝ) = ∑ i, p i * (z i o : ℝ))
    (hb : ∀ l, (b l : ℝ) = ∑ i, p i * (t i l : ℝ)) : X D a b :=
  hull_unconditional D z t hx p hn hs a b ha hb

end QGrid
