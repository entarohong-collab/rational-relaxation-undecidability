import QAllocateColor
import QAllocatePerm
import Mathlib.Tactic.Ring

/-! Allocation with one prescribed bit per request and two colors at every even vertex. -/
namespace QCube
namespace Allocation

variable {m : ℕ} {L A R : Type} [Fintype R]

def tailRequest (q : Option (Sites m × Bool)) : Option (Bit (Sites m) × Bool) :=
  q.map (fun p => (.inr p.1, p.2))

theorem make_book (code : R ↪ (Fin m → Bool)) (u : Request (Sites m) L A R) :
    Nonempty (Book u) := by
  classical
  obtain ⟨t, ht⟩ := listings code (fun r => tailRequest (u.tail r))
  choose targets gates using fun l => listings code (fun r => u.sw r l)
  choose sw hs using fun l => t.switch (targets l)
  choose aux ha using fun a =>
    t.auxiliary (fun s => u.side s a) (fun r => u.pair r a) (u.split a)
  refine ⟨⟨headLabel, ⟨t.tag, t.injective⟩, sw, aux, (fun l i => color (sw l i).val),
    t.separate, heads_differ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l s
    rw [(hs l).1 s]
    rfl
  · intro a s
    rw [(ha a).1 s]
    rfl
  · intro r l
    change obey (sw l (t.tag r)).val _
    rw [(hs l).2 r]
    exact gates l r
  · intro r a j v eq
    change trail (aux a (t.tag r)) j = v
    rw [(ha a).2.2]
    exact ht r (.inr j) v (by rw [eq]; rfl)
  · intro r a b
    exact (ha a).2.1 r b
  · intro a a' i j
    exact congrFun (((ha a).2.2 i).trans ((ha a').2.2 i).symm) j
  · intro l b hb v
    obtain ⟨o, off, cv, nei⟩ := both_colors b hb v
    refine ⟨(sw l).symm o, ?_, ?_, ?_, ?_⟩
    · intro s e
      have H : headLabel s = o := ((hs l).1 s).symm.trans ((sw l).eq_symm_apply.mp e)
      apply off
      rw [← H]
      exact fun _ _ _ _ => rfl
    · intro r e
      have H : (targets l).tag r = o := ((hs l).2 r).symm.trans ((sw l).eq_symm_apply.mp e)
      exact off (H ▸ (targets l).plain r)
    · simpa only [Equiv.apply_symm_apply] using cv
    · simpa only [Equiv.apply_symm_apply] using nei

theorem available (p : ℕ) : (p + 2) * (p + 17)^2 ≤ 2^(p + 10) := by
  induction p with
  | zero => decide
  | succ p ih =>
    calc
      _ ≤ (p + 2) * (p + 17)^2 * 2 := by ring_nf; omega
      _ ≤ 2^(p + 10) * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2^(p.succ + 10) := (Nat.pow_succ _ _).symm

end Allocation

/-- Six tail coordinates suffice in addition to a binary name for each request. -/
theorem allocate_of_card (m : ℕ) {L A R : Type} [Fintype R]
    (h : Fintype.card R ≤ 2^m) (u : Request (Fin (m+6)) L A R) :
    Nonempty (Book u) := by
  have e : Fintype.card R ≤ Fintype.card (Fin m → Bool) := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le e
  exact Allocation.make_book code u

theorem allocate (M : ℕ) : ∃ N, ∀ n : ℕ, N ≤ n →
    ∀ (L A R : Type) [Fintype L] [Fintype A] [Fintype R],
    Fintype.card R ≤ M * (n+1)^2 → ∀ u : Request (Fin n) L A R, Nonempty (Book u) := by
  refine ⟨M + 16, ?_⟩
  intro n hn L A R _ _ _ h u
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 16 := ⟨n - 16, by omega⟩
  apply allocate_of_card (p+10) _ u
  exact h.trans ((Nat.mul_le_mul_right ((p+17)^2) (show M ≤ p + 2 by omega)).trans
    (Allocation.available p))

end QCube
