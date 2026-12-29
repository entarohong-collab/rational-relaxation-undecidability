import QFamilyIndex

/-! The same finite index set describes all parameters, with two opposite shifts. -/
namespace QGrid
open QChart QPacket QCube

namespace Indexing

variable {L W C J : Type} [DecidableEq L] [Fintype C]

def shifted (L C : Type) [DecidableEq L] [Fintype C] (j : J) : Entry L C J :=
  ⟨cal L C j, peak true, true, 0, .inr rfl, .inr ⟨rfl,rfl⟩⟩

theorem shifted_iff (u : Entry L C J) (j : J) :
    u = shifted L C j ↔ u.layer = cal L C j ∧ u.moved = true := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rcases u with ⟨m,b,r,t,hg,ht⟩
    change m = cal L C j ∧ r = true → _
    rintro ⟨rfl,rfl⟩
    have hb : b = peak true := hg.resolve_left (by decide)
    have hz : t = 0 := (ht.resolve_left (fun h => Bool.noConfusion h.1)).2
    subst b t
    rfl

def place (l : L) (C J : Type) (w : W) : Dim l W C J :=
  .inl ⟨wt w, by intro h; contradiction⟩

variable [DecidableEq C] [DecidableEq J]

theorem opposite (D : ℕ → Tests L W J) (mv : Moves D) (l : L) :
    Q21.Opposite (fun n => item (D n) l (C := C)) := by
  classical
  obtain ⟨a,b,o,ab,hm⟩ := mv
  refine ⟨shifted L C a, shifted L C b, place l C J o, ?_, ?_⟩
  · intro e
    exact ab (Sum.inr.inj (Sum.inr.inj (congrArg Entry.layer e)))
  intro n u j
  have hk (i : J) := (hm n i).1
  have ha (i : J) := (hm n i).2.1
  have ht (i : J) := (hm n i).2.2.1
  rcases j with ⟨i,ne⟩|v
  · simp only [item,dropAt,place,Sum.elim_inl,Sum.inl.injEq,Subtype.mk.injEq,
      Q21.step,shifted_iff]
    rcases i with m|⟨k,v⟩|⟨h,i⟩|c|e|j|w
    · simp [point,wt]
    · rcases u.layer with k'|h|j <;> simp [point,wt,ha]
    · simp [point,wt]
    · simp [point,wt]
    · rcases u.layer with k'|h|j <;> simp [point,wt,hk]
    · simp [point,wt]
    · cases u.layer with
      | inl k => simp [point,wt,cal]
      | inr aux =>
        cases aux with
        | inl h => simp [point,wt,cal]
        | inr i =>
          cases u.moved
          · simp [point,wt,Zval]
          · have hw := (hm n i).2.2.2 w
            simp [point,wt,cal,Zval,hw,Q21.step]
            by_cases ia : i = a <;> by_cases ib : i = b <;> simp [ia,ib]
  · simp only [item,dropAt,place,Sum.elim_inr,Sum.inr_ne_inl,↓reduceIte,add_zero]
    rcases u.layer with k|h|j <;> simp [times,ht]

end Indexing
open Indexing

theorem enumerate_family {L W J : Type} [Fintype L] [Fintype W] [Fintype J]
    [DecidableEq L] [DecidableEq W] [DecidableEq J]
    (D : ℕ → Tests L W J) (good : ∀ n, Good (D n)) (mv : Moves D) (l : L)
    (C : Type) [Fintype C] [DecidableEq C] :
    ∃ (A : Type) (_ : Fintype A) (x : ℕ → A → Dim l W C J → ℤ),
      Q21.Opposite x ∧ (∀ n, Function.Injective (x n)) ∧
      ∀ n, Set.range (x n) = Reduced (D n) l C := by
  classical
  let _ : Fintype (Entry L C J) := Fintype.ofInjective code code_inj
  exact ⟨Entry L C J, inferInstance, fun n => item (D n) l,
    opposite D mv l, fun n => distinct (D n) (good n) l, fun n => all_points (D n) l⟩

end QGrid
