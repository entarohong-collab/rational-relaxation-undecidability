import QClip
import QCross
import QOrdinary
import QReserve
import QPrimary

/-! One simultaneous assignment of physical roles to the odd labels. -/
namespace QGrid
open QChart QCube QPacket

variable {L W C J R : Type} [Fintype C] [DecidableEq C] [DecidableEq L]
  {u : Wishes L C R} (B : Book (u.request J))

def gates (i : Label C) (l : L) : Label C := B.sw l i
def auxes (i : Label C) (a : Aux L C) : Label C := B.aux a i
def paid (d : Duty L C J) : Label C := B.job (.inr d)
def wall (k : R) : Label C := B.job (.inl k)

def secondary (i : Label C) : Prop := ∀ s, B.main s ≠ i
def free (i : Label C) : Prop := secondary B i ∧ ∀ r, B.job r ≠ i

theorem tail_other (i : Label C) (h : secondary B i) : Other (auxes B i) := by
  intro a hz
  have hg : (B.aux a i).val = peak false ∨ (B.aux a i).val = peak true :=
    peak_of_zero _ hz
  have eq (v : Bool) (ht : (B.aux a i).val = peak v) : False := by
    have he : ∃ s, (u.request J).side s a = v := by
      have hd := (u.request J).split a
      cases v <;> cases h₀ : (u.request J).side false a <;>
        cases h₁ : (u.request J).side true a <;> first
        | exact ⟨false,h₀⟩
        | exact ⟨true,h₁⟩
        | exact False.elim (hd (h₀.trans h₁.symm))
    obtain ⟨s,hs⟩ := he
    apply h s
    apply (B.aux a).injective
    exact Subtype.ext ((B.peak_aux a s).trans (by rw [hs,ht]))
  exact hg.elim (eq false) (eq true)

variable [Fintype L] [Fintype W]

def Plan (D : Tests L W J) (Q : ℤ) (P : Bool → Row L W C J)
    (V : (L × C) ⊕ J → Cube C → Prop) : Prop :=
  (∀ s, Valid D (P s)) ∧
  (∀ a s, V a (peak s) → ∃ t, score D (P t) (.inr a) (peak s) false 0 < 0) ∧
  (∀ l b (z : ℤ), (∀ s, 0 ≤ score D (P s) (.inl l) b false (Pi.single l z)) →
    |z| ≤ Q ∧ (∀ s, b ≠ peak s) ∧ (zeroTail b → z = 0))

omit [DecidableEq C] in
theorem all_plan (D : Tests L W J) (Q : ℤ) (P : Bool → Row L W C J)
    (V : (L × C) ⊕ J → Cube C → Prop) (h : Primary D Q P) : Plan D Q P V := by
  refine ⟨h.1,fun a s _ => ?_,h.2.2⟩
  have pick : ∃ t, mainSide t (auxType D a) = s := by
    cases s <;> rcases h' : auxType D a with u | (_|_) <;>
      first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  obtain ⟨t,rfl⟩ := pick
  exact ⟨t,h.2.1 a t⟩

structure Roster (D : Tests L W J) (V : (L × C) ⊕ J → Cube C → Prop) (Q : ℤ) (F : Label C → Row L W C J) : Prop where
  valid : ∀ i, Valid D (F i)
  principal : Plan D Q (fun s => F (B.main s)) V
  reserves : Reserve D Q (fun d => F (paid B d)) (gates B ∘ paid B) (auxes B ∘ paid B)
  reject : ∀ i, secondary B i → Reject D Q (F i) (gates B i) (auxes B i)
  near : ∀ i, free B i → Ordinary D Q (F i) (gates B i) (auxes B i) (fun l => B.sign l i)
  idle : ∀ k, (F (wall B k)).time = 0

theorem assign [Fintype J] [Nonempty C] (D : Tests L W J) (good : Good D)
    (V : (L × C) ⊕ J → Cube C → Prop)
    (plan : ∃ Q : ℤ, 3 ≤ Q ∧ ∃ P, Plan D Q P V) : ∃ Q F, Roster B D V Q F := by
  classical
  obtain ⟨Q,hQ,P,hP⟩ := plan
  have same (i : Label C) : SameTail (auxes B i) := fun a a' j => B.same a a' i j
  obtain ⟨V,hV⟩ := build_reserve D good.2.1 Q hQ (gates B ∘ paid B) (auxes B ∘ paid B)
    (fun d l => B.gate (.inr d) l) (fun d => same _) (fun d => B.pair (.inr d))
  have chooseRow (i : Label C) :
      ∃ F : Row L W C J, Valid D F ∧
        (∀ s, B.main s = i → F = P s) ∧ (∀ d, paid B d = i → F = V d) ∧
        (secondary B i → Reject D Q F (gates B i) (auxes B i)) ∧
        (free B i → Ordinary D Q F (gates B i) (auxes B i) (fun l => B.sign l i)) ∧
        (∀ k, wall B k = i → F.time = 0) := by
    by_cases hs : secondary B i
    · by_cases hj : ∃ r, B.job r = i
      · obtain ⟨k|d,rfl⟩ := hj
        · obtain ⟨F,v,r,t⟩ := build_dormant D Q hQ _ _ (same _) (tail_other B _ hs)
          refine ⟨F,v,fun s h => (hs s h).elim,?_,fun _ => r,?_,fun _ _ => t⟩
          · intro d h
            cases B.job.injective h
          · exact fun hf => (hf.2 _ rfl).elim
        · have hv := hV.1 d
          refine ⟨V d,hv.1,fun s h => (hs s h).elim,?_,fun _ => hv.2,?_,?_⟩
          · intro d' h
            exact congrArg V (Sum.inr.inj (B.job.injective h)).symm
          · exact fun hf => (hf.2 _ rfl).elim
          · intro k h
            cases B.job.injective h
      · obtain ⟨F,hF⟩ := build_ordinary D Q hQ _ _ (same _) (tail_other B _ hs)
          (fun l => B.sign l i)
        exact ⟨F,hF.1,fun s e => (hs s e).elim,fun d e => (hj ⟨_,e⟩).elim,
          fun _ => hF.2.1, fun _ => hF, fun k e => (hj ⟨_,e⟩).elim⟩
    · unfold secondary at hs
      push Not at hs
      obtain ⟨s,rfl⟩ := hs
      refine ⟨P s,hP.1 s,?_,fun d h => (B.sep s _ h.symm).elim,fun h => (h s rfl).elim,
        fun h => (h.1 s rfl).elim,fun k h => (B.sep s _ h.symm).elim⟩
      intro t eq
      cases s <;> cases t <;> first | rfl | exact (B.diff eq).elim | exact (B.diff eq.symm).elim
  choose F hf using chooseRow
  have hp : (fun s => F (B.main s)) = P := funext fun s => (hf _).2.1 s rfl
  have hv : (fun d => F (paid B d)) = V := funext fun d => (hf _).2.2.1 d rfl
  exact ⟨Q,F,fun i => (hf i).1,hp.symm ▸ hP,hv.symm ▸ hV,
    fun i => (hf i).2.2.2.1,fun i => (hf i).2.2.2.2.1,fun k => (hf _).2.2.2.2.2 k rfl⟩

end QGrid

