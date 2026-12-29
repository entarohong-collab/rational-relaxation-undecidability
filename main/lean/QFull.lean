import QFullPlane

/-! An affine equation on all the inputs vanishes on the ambient slice. -/
namespace QGrid
open QChart QCube QPacket Recover

variable {L W C J : Type} [Fintype L] [Fintype C] [Fintype W] [Fintype J]
    [DecidableEq L] [DecidableEq C] [DecidableEq J] (D : Tests L W J)

theorem full [Nonempty L] (good : Good D) (hc : 1 ≤ Fintype.card C)
    (P : Physical L W C J) (h : ∀ z t, X D z t → slack P z t = 0) :
    ∀ z t, slack P z t = 0 := by
  obtain ⟨l⟩ := ‹Nonempty L›
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp hc
  have ev (m : Mode L C J) (b : Cube C) (hb : weight b % 2 = 0) :
      P.1 (point D m b false) = 0 := by
    have a : times D m false 0 = 0 := by
      funext i
      rcases m with i|(i|i) <;> simp [times,Zval]
    have v := h _ _ ⟨m,b,false,0,Or.inl rfl,Or.inl ⟨rfl,hb,Or.inl rfl⟩,rfl,rfl⟩
    simpa [slack,a,timer] using v
  have tp (i : L) : P.2 i = 0 := by
    let b := pair (.inl false) (.inr c)
    have hb : weight b % 2 = 0 := by
      unfold b
      rw [pair_weight _ _ (by simp)]
    have ht : ¬zeroTail b := fun k => by have a := k c; simp [b,pair] at a
    have v := h _ _ ⟨.inl i,b,false,Pi.single i 1,Or.inl rfl,
      Or.inl ⟨rfl,hb,Or.inr ⟨ht,1,by decide,rfl⟩⟩,rfl,rfl⟩
    have t : timer P.2 (Pi.single i 1) = P.2 i := by
      unfold timer
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        simp [ne]
      · simp
    have ts : times (C := C) D (.inl i) false (Pi.single i 1) = Pi.single i 1 := by
      funext j
      simp [times]
    simpa only [slack,ev _ b hb,ts,t,zero_add] using v
  have time (t : L → ℤ) : timer P.2 t = 0 := by simp [timer,tp]
  have rem := latent_only D P.1 good l c ev
  have final : ∀ w, coef P.1 (wt w) = 0 := by
    refine good.2.2.1 (fun w => coef P.1 (wt w)) ?_
    intro j
    have v := h _ _ ⟨cal L C j,peak true,true,0,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,rfl,rfl⟩
    simp only [slack,time,add_zero] at v
    rw [rem] at v
    simpa [point,wt,Zval] using v
  intro z t
  simp [slack,time,rem,final]

end QGrid
