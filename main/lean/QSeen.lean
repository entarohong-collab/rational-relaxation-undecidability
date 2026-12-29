import QAssign

/-! At a comparison point, the two close ordinary rows put a sharp bound on time.
Only the rejection at a projection row's own odd label is used. -/
namespace QGrid
open QChart QPacket QCube

variable {L W C J R : Type} [Fintype C] [DecidableEq C] [DecidableEq L]
  {u : Wishes L C R} (B : Book (u.request J))

def Seen (D : Tests L W J) (m : Mode L C J) (b : Cube C) (r : Bool)
    (i : Label C) : Prop :=
  ∀ k, wall B k = i → r = false ∧ Marks D u k m b

theorem main_seen (D : Tests L W J) (m : Mode L C J) (b : Cube C) (r s : Bool) :
    Seen B D m b r (B.main s) :=
  fun _ h => (B.sep s _ h.symm).elim

theorem paid_seen (D : Tests L W J) (m : Mode L C J) (b : Cube C) (r : Bool)
    (d : Duty L C J) : Seen B D m b r (paid B d) := by
  intro k hk
  cases B.job.injective hk

theorem marked_seen (D : Tests L W J) (m : Mode L C J) (i : Label C) :
    Seen B D m (Uses (gates B i) (auxes B i) D m).val false i := by
  rintro k rfl
  refine ⟨rfl,?_⟩
  rcases m with l|a
  · exact B.gate (.inl k) l
  · exact ⟨B.tail (.inl k) _, B.pair (.inl k) _⟩

variable [Fintype L] [Fintype W] {D : Tests L W J} {Q : ℤ}
    {F : Label C → Row L W C J}

theorem listed_of_seen {V : (L × C) ⊕ J → Cube C → Prop} (H : Roster B D V Q F)
    (m : Mode L C J) (b : Cube C) (r : Bool) (t : L → ℤ) (ch : Chart m b r)
    (gateOK : ∀ a, m = .inr a → r = false → t = 0 → V a b)
    (ok : ∀ i, Seen B D m b r i → 0 ≤ score D (F i) m b r t) : Listed m b r t := by
  have small := H.reserves.2 m b r t ch (fun d => ok _ (paid_seen B D m b r d))
  rcases m with l|a
  · have rf : r = false := ch.resolve_right id
    subst r
    have eq : t = Pi.single l (t l) := by
      funext k
      by_cases h : k = l
      · subst k
        rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h,small k h]
    generalize (t l) = z at eq
    subst t
    obtain ⟨hb,hp,ht⟩ :=
      H.principal.2.2 l b z (fun s => ok _ (main_seen B D _ _ _ s))
    have ev : weight b % 2 = 0 := by
      by_contra hn
      obtain ⟨i,h⟩ := (B.sw l).surjective ⟨b,by omega⟩
      have eq : (gates B i l).val = b := congrArg Subtype.val h
      have hi : secondary B i := by
        rintro s rfl
        exact hp s (eq.symm.trans (B.peak_sw l s))
      have hs := marked_seen B D (.inl l) i
      change Seen B D (.inl l) (gates B i l).val false i at hs
      rw [eq] at hs
      have no := (H.reject i hi).1 l z hb
      rw [eq] at no
      exact (not_lt.mpr (ok i hs)) no
    have bound (v : Bool) : if v then z ≤ 2 else -2 ≤ z := by
      obtain ⟨i,hi,hj,hv,hk⟩ := B.nearby l b ev v
      have h := (H.near i ⟨hi,hj⟩).2.2 l b ev hk z (ok i (fun k e => (hj _ e).elim))
      simpa only [hv] using h
    refine .inl ⟨rfl,ev,?_⟩
    by_cases thin : zeroTail b
    · left
      simp [ht thin]
    · exact .inr ⟨thin,z,abs_le.mpr ⟨bound false,bound true⟩,rfl⟩
  · change t = 0 at small
    subst t
    cases r
    · refine .inl ⟨rfl,?_,Or.inl rfl⟩
      by_contra hn
      obtain ⟨i,h⟩ := (B.aux (auxType D a)).surjective ⟨b,by omega⟩
      have eq : (auxes B i (auxType D a)).val = b := congrArg Subtype.val h
      have hs := marked_seen B D (.inr a) i
      change Seen B D (.inr a) (auxes B i (auxType D a)).val false i at hs
      rw [eq] at hs
      by_cases hi : secondary B i
      · apply not_lt.mpr (ok i hs)
        have no := (H.reject i hi).2 a
        rwa [eq] at no
      unfold secondary at hi
      push Not at hi
      obtain ⟨s,rfl⟩ := hi
      have eb : b = peak (mainSide s (auxType D a)) := eq.symm.trans (B.peak_aux _ _)
      obtain ⟨t,fail⟩ := H.principal.2.1 a _ (eb ▸ gateOK a rfl rfl rfl)
      rw [← eb] at fail
      exact (not_lt.mpr (ok _ (main_seen B _ _ _ _ t))) fail
    · exact .inr ⟨rfl,rfl⟩

end QGrid

