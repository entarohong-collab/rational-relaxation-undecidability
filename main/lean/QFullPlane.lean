import QFullEven

/-! Recover every coordinate coefficient, including those shared by different charts. -/
namespace QGrid.Recover
open QChart QCube QPacket

variable {L W C J : Type} [DecidableEq L] [DecidableEq C] [DecidableEq J]
    [Fintype C] (D : Tests L W J)

def blank : Cube C := fun _ => false

theorem read_cube (p : Plane L W C J) (c : C)
    (h : ∀ m b, weight b % 2 = 0 → p (point D m b false) = 0)
    (m : Mode L C J) :
    coef p (sel m) = 0 ∧ ∀ i, coef p (address D m i) = 0 := by
  have h0 := h m blank (by simp [blank,weight])
  rw [decompose] at h0
  have u : coef p (sel m) = 0 := by simpa [coef,blank,Zval] using h0
  refine ⟨u,kill_bits c _ ?_⟩
  intro i j e
  have g := h m (pair i j) (by rw [pair_weight i j e])
  rw [pair_eval _ _ _ _ _ e,u,zero_add] at g
  exact g

private theorem expandGround {I : Type} [Fintype I] [DecidableEq I]
    (p : (I → ℤ) →+ ℚ) (z : I → ℤ) :
    p z = ∑ i, p (Pi.single i (z i)) := by
  rw [← map_sum]
  apply congrArg p
  funext i
  let g : (I → ℤ) →+ ℤ := ⟨⟨fun a => a i,rfl⟩,fun _ _ => rfl⟩
  change z i = g (∑ j, (Pi.single j (z j) : I → ℤ))
  rw [map_sum,Finset.sum_eq_single i]
  · simp [g]
  · intro j _ e
    exact Pi.single_eq_of_ne (Ne.symm e) _
  · simp

variable [Fintype L] [Fintype W] [Fintype J]

theorem latent_only (p : Plane L W C J) (good : Good D) (l : L) (c : C)
    (h : ∀ m b, weight b % 2 = 0 → p (point D m b false) = 0)
    (z : Ground L W C J) :
    p z = ∑ w, coef p (wt w) * (z (wt w) : ℚ) := by
  classical
  have hz := read_cube D p c h
  have hs : ∀ m, coef p (sel m) = 0 := fun m => (hz m).1
  have hw : ∀ u : L × Bit C, coef p (sw u.1 u.2) = 0 :=
    fun u => (hz (.inl u.1)).2 u.2
  have hy : ∀ u : (L × C) × Bool, coef p (sy u.1 u.2) = 0 :=
    fun u => (hz (.inr (.inl u.1))).2 (.inl u.2)
  have hc : ∀ i, coef p (ct i) = 0 := fun i => (hz (.inr (.inl (l,c)))).2 (.inr i)
  have hd : ∀ j, coef p (dt j) = 0 := fun j => (hz (.inr (.inr j))).2 (.inl true)
  obtain ⟨j,k,hj,hk,_⟩ := good.1
  have ht (b : Bool) : coef p (et b) = 0 := by
    cases b
    · rw [← hj]
      exact (hz (.inr (.inr j))).2 (.inl false)
    · rw [← hk]
      exact (hz (.inr (.inr k))).2 (.inl false)
  rw [expandGround p z]
  simp only [at_one]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type]
  have hw' (u : L × Bit C) : coef p (.inr (.inl u)) = 0 := hw u
  have hy' (u : (L × C) × Bool) : coef p (.inr (.inr (.inl u))) = 0 := hy u
  unfold sel at hs
  unfold ct at hc
  unfold dt at hd
  unfold et at ht
  simp only [hs,hw',hy',hc,ht,hd,zero_mul,Finset.sum_const_zero,zero_add]

end QGrid.Recover
