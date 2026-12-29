import QCost
import QPrimitive
import Hilbert10.Computability
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Basic

/-! Bounded search over an integer box with a fixed finite set of coordinates.
No encoding of an entire function space is needed. -/
namespace Q21.Height

variable {α ι : Type} [Primcodable α]

theorem all_fin [Fintype ι] (p : α → ι → Prop)
    (h : ∀ i, PrimrecPred fun u => p u i) : PrimrecPred fun u => ∀ i, p u i := by
  classical
  suffices ∀ s : Finset ι, PrimrecPred fun u => ∀ i ∈ s, p u i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact (Primrec.eq.comp (Primrec.const (0 : ℕ)) (Primrec.const 0)).of_eq (by simp)
  | @insert i s _ ih => exact ((h i).and ih).of_eq (by simp)

theorem sum_int [Fintype ι] (p : α → ι → ℤ)
    (h : ∀ i, Primrec fun u => p u i) : Primrec fun u => ∑ i, p u i := by
  classical
  suffices ∀ s : Finset ι, Primrec fun u => ∑ i ∈ s, p u i from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact (Primrec.const 0).of_eq (by simp)
  | @insert i s hi ih => exact (add_int.comp (h i) ih).of_eq (by simp [hi])

private theorem all_lt {B : α → ℕ} (hb : Primrec B) (p : α → ℕ → Prop)
    (h : PrimrecPred fun u : α × ℕ => p u.1 u.2) :
    PrimrecPred fun a => ∀ n < B a, p a n := by
  classical
  have run := Primrec.nat_rec' (g := fun _ : α => true)
    (h := fun a (r : ℕ × Bool) => if p a r.1 then r.2 else false)
    hb (Primrec.const true)
    (Primrec.ite (h.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd) (Primrec.const false))
  apply (Primrec.eq.comp run (Primrec.const true)).of_eq
  intro a
  induction B a with
  | zero => simp
  | succ n ih =>
    rw [Nat.forall_lt_succ_right]
    cases em (p a n) with
    | inl h' => simpa [h'] using ih
    | inr h' => simp [h']

private theorem all_int {B : α → ℕ} (hb : Primrec B) (p : α → ℤ → Prop)
    (h : PrimrecPred fun u : α × ℕ => p u.1 ((u.2 : ℤ) - B u.1)) :
    PrimrecPred fun a => ∀ z : ℤ, |z| ≤ (B a : ℤ) → p a z := by
  have test := all_lt (Primrec.succ.comp (Primrec.nat_add.comp hb hb))
    (fun a n => p a ((n : ℤ) - B a)) h
  apply test.of_eq
  intro a
  constructor
  · intro ht z hz
    have hz' := abs_le.mp hz
    have e : (((z + B a).toNat : ℤ) - B a) = z := by omega
    exact e ▸ ht (z + B a).toNat (by omega)
  · intro ht n hn
    exact ht _ (abs_le.mpr (by omega))

/-- The test on a box needs only coordinatewise primitive recursion. -/
theorem all_box [Fintype ι] {B : α → ℕ} (hb : Primrec B) (p : α → (ι → ℤ) → Prop)
    (h : ∀ {β : Type} [Primcodable β] (f : β → α) (z : β → ι → ℤ),
      Primrec f → (∀ i, Primrec fun u => z u i) → PrimrecPred fun u => p (f u) (z u)) :
    PrimrecPred fun a => ∀ w : ι → ℤ, (∀ i, |w i| ≤ (B a : ℤ)) → p a w := by
  classical
  have step (s : Finset ι) : ∀ {β : Type} [Primcodable β] (f : β → α) (z : β → ι → ℤ),
      Primrec f → (∀ i, Primrec fun u => z u i) →
      PrimrecPred fun u => ∀ w : ι → ℤ, (∀ i ∈ s, |w i| ≤ (B (f u) : ℤ)) →
        (∀ i ∉ s, w i = z u i) → p (f u) w := by
    induction s using Finset.induction_on with
    | empty =>
      intro β _ f z hf hz
      apply (h f z hf hz).of_eq
      intro u
      constructor
      · intro hp w _ hw
        have : w = z u := funext fun i => hw i (by simp)
        exact this.symm ▸ hp
      · exact fun H => H (z u) (by simp) (by simp)
    | @insert i s hi ih =>
      intro β _ f z hf hz
      let upd (u : β) (x : ℤ) (j : ι) := if j = i then x else z u j
      have hh := ih (fun u : β × ℕ => f u.1)
        (fun u => upd u.1 ((u.2 : ℤ) - B (f u.1))) (hf.comp Primrec.fst) (by
          intro j
          by_cases hj : j = i
          · simp only [upd, ite_eq_left hj]
            exact Primrec.int_subNat.comp Primrec.snd ((hb.comp hf).comp Primrec.fst)
          · simp only [upd, ite_eq_right hj]
            exact (hz j).comp Primrec.fst)
      have H := all_int (hb.comp hf) (fun u x =>
        ∀ w : ι → ℤ, (∀ j ∈ s, |w j| ≤ (B (f u) : ℤ)) →
          (∀ j ∉ s, w j = upd u x j) → p (f u) w) hh
      apply H.of_eq
      intro u
      constructor
      · intro hr w hw hg
        refine hr (w i) (hw i (Finset.mem_insert_self _ _)) w
          (fun j hj => hw j (Finset.mem_insert_of_mem hj)) ?_
        intro j hj
        by_cases hj' : j = i
        · simp [upd,hj']
        · simpa [upd,hj'] using hg j (by simp [hj',hj])
      · intro hr x hx w hw hg
        have e : w i = x := by simpa [upd] using hg i hi
        apply hr w
        · exact (Finset.forall_mem_insert _ _ _).mpr ⟨e.symm ▸ hx,hw⟩
        · intro j hj
          obtain ⟨hne,hout⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
          simpa [upd,hne] using hg j hout
  simpa using step Finset.univ id (fun _ _ => 0) Primrec.id (fun _ => Primrec.const 0)

end Q21.Height
