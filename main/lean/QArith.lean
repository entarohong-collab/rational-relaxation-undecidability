import QArithGate
import QArithSlots

/-! Fixed-size sign data for an arbitrary finite positive arithmetic scheme. -/
namespace QPacket
namespace Encoding
noncomputable section

abbrev Port := Option Bool
abbrev Query (V E : Type) := V ⊕ (E × Bool × Port)
abbrev Bank (V E : Type) := Option (Query V E)

variable {V E : Type}
open SwitchLogic

def lab (v : V) : Bank V E := some (.inl v)
def wire (e : E) (p : Bool) (i : Port) : Bank V E := some (.inr (e,p,i))
def base : Bank V E := none

def testVec (s : Scheme V E) (n : ℕ) : V ⊕ Bool → Bank V E → ℤ
  | .inl v => basis (lab v) - basis base
  | .inr false => basis (lab s.pin) - ((n:ℤ)+1) • basis base
  | .inr true => ((n:ℤ)+2) • basis base - basis (lab s.pin)

def indexAt (s : Scheme V E) (e : E) : Port → V
  | none => s.left e
  | some false => s.right e
  | some true => s.out e

def top (s : Scheme V E) : Query V E → Bool → Bank V E → ℤ
  | .inl v, _ => basis (lab v)
  | .inr (e,p,i), true =>
      if p then basis (lab (indexAt s e i)) - basis base
      else basis (lab (indexAt s e i))
  | .inr (e,p,none), false => basis (wire e p (some false))
  | .inr (e,p,some false), false => basis (wire e p (some true))
  | .inr (e,p,some true), false =>
      if s.mul e then basis (wire e p (some true))
      else basis (wire e p (some false)) + basis (wire e p (some true))

def bot (s : Scheme V E) : Query V E → Bool → Bank V E → ℤ
  | .inl _, _ => basis base
  | .inr _, true => basis base
  | .inr (e,p,some false), false =>
      if s.mul e then basis (wire e p (some false)) else basis (wire e p none)
  | .inr (e,p,_), false => basis (wire e p none)

def ratios (s : Scheme V E) (n : ℕ) : Ratios (Query V E) (Bank V E) (V ⊕ Bool) :=
  ⟨testVec s n,top s,bot s⟩

theorem affine_test (s : Scheme V E) (n : ℕ) (j : V ⊕ Bool) (w : Bank V E) :
    testVec s n j w = testVec s 0 j w + (n : ℤ) * (testVec s 1 j w - testVec s 0 j w) := by
  rcases j with v|(_|_) <;> simp [testVec] <;> ring

private theorem shift_window {n : ℕ} {x y : ℚ} (h : Window n x y)
    (hn : 0 < n) (p : Bool) :
    Window (idx p n) (if p then x-y else x) y := by
  cases p
  · exact h
  · simp only [idx,↓reduceIte,Window,Nat.cast_sub hn,Nat.cast_one]
    exact ⟨h.1,by linarith only [h.2.1], by linarith only [h.2.2]⟩

private theorem shift_pos {n : ℕ} {x y : ℚ} (h : Window n x y)
    (h' : 0 < x-y) : 0 < n := by
  by_contra! he
  have hz : n = 0 := by omega
  subst n
  have := h.2.2
  norm_num at this
  linarith

private theorem read_left {a b c d : ℚ} {n : ℕ} (h : Same a b c d) (g : Window n c d) :
    Window n a b := by
  obtain ⟨m,hm,hm'⟩ := h
  rwa [window_unique g hm']

variable [Fintype V] [Fintype E]

private theorem gate_queries (s : Scheme V E) (x : V → ℕ) (hx : ∀ i, 0 < x i)
    (f g : Bank V E → ℚ) (hg : ∀ i, Window (x i) (g (lab i)) (g base))
    (e : E) (p : Bool) :
    (∀ j : Port, Same (eval f (top s (.inr (e,p,j)) false))
      (eval f (bot s (.inr (e,p,j)) false))
      (eval g (top s (.inr (e,p,j)) true)) (eval g (bot s (.inr (e,p,j)) true))) ↔
    Gate (s.mul e) p (x (s.left e)) (x (s.right e)) (x (s.out e))
      (f (wire e p none)) (f (wire e p (some false))) (f (wire e p (some true))) := by
  have h (i : Port) :
      Window (idx p (x (indexAt s e i))) (eval g (top s (.inr (e,p,i)) true))
        (eval g (bot s (.inr (e,p,i)) true)) := by
    simpa [top,bot,apply_ite (eval g)] using
      shift_window (hg (indexAt s e i)) (hx _) p
  have hh (i : Port) :
      Same (eval f (top s (.inr (e,p,i)) false)) (eval f (bot s (.inr (e,p,i)) false))
        (eval g (top s (.inr (e,p,i)) true)) (eval g (bot s (.inr (e,p,i)) true)) ↔
      Window (idx p (x (indexAt s e i))) (eval f (top s (.inr (e,p,i)) false))
        (eval f (bot s (.inr (e,p,i)) false)) :=
    ⟨fun t => read_left t (h i),fun t => ⟨_,t,h i⟩⟩
  simp only [hh]
  constructor
  · intro g'
    simpa only [Gate,top,bot,indexAt,apply_ite (eval f),eval_add,eval_basis] using
      And.intro (g' none) (And.intro (g' (some false)) (g' (some true)))
  · intro g' i
    rcases i with _|(_|_)
    · simpa [indexAt,top,bot] using g'.1
    · simpa [indexAt,top,bot,apply_ite (eval f)] using g'.2.1
    · simpa [indexAt,top,bot,apply_ite (eval f)] using g'.2.2

theorem circuit (s : Scheme V E) (n : ℕ) : possible (ratios s n) ↔ s.Model n := by
  constructor
  · rintro ⟨f,g,_,hs,hw⟩
    have ht (i : V) : Same (f (lab i)) (f base) (g (lab i)) (g base) := by
      simpa [ratios,top,bot] using hw (.inl i)
    choose x h using ht
    have hg (i : V) := (h i).2
    have hx (i : V) : 0 < x i := by
      apply shift_pos (hg i)
      simpa [ratios,testVec] using hs (.inl i)
    refine ⟨x,hx,?_,?_⟩
    · have l := hs (.inr false)
      have r := hs (.inr true)
      simp only [ratios,testVec,eval_sub,eval_scale,eval_basis] at l r
      push_cast at l r
      apply window_unique (hg s.pin)
      refine ⟨(hg s.pin).1,?_,?_⟩ <;> push_cast <;> linarith
    · intro e
      apply read_gate (hx _) (hx _) (hx _)
      intro p
      exact ⟨_,_,_,(gate_queries s x hx f g hg e p).mp (fun j => hw (.inr (e,p,j)))⟩
  · rintro ⟨x,hx,hpin,he⟩
    have H (e : E) (p : Bool) :
        ∃ u v w : ℚ, Gate (s.mul e) p (x (s.left e)) (x (s.right e)) (x (s.out e)) u v w ∧
          0 < u ∧ 0 < v ∧ 0 < w := by
      rw [he e]
      exact make_gate (s.mul e) p _ _ (hx _) (hx _)
    choose u v w hh using H
    let g : Bank V E → ℚ
      | none => 1
      | some (.inl i) => x i + 1/2
      | some (.inr _) => 1
    let f : Bank V E → ℚ
      | none => 1
      | some (.inl i) => x i + 1/2
      | some (.inr (e,p,none)) => u e p
      | some (.inr (e,p,some false)) => v e p
      | some (.inr (e,p,some true)) => w e p
    have hg (i : V) : Window (x i) (g (lab i)) (g base) := by
      change Window (x i) ((x i : ℚ)+1/2) 1
      norm_num [Window]
    refine ⟨f,g,?_,?_,?_⟩
    · rintro (_ | (i|⟨e,p,_|(_|_)⟩))
      · exact one_pos
      · exact num_pos (hg i)
      · exact (hh e p).2.1
      · exact (hh e p).2.2.1
      · exact (hh e p).2.2.2
    · rintro (i|(_|_))
      · have hp : (1 : ℚ) ≤ x i := by exact_mod_cast hx i
        simp [ratios,testVec,lab,base,g]
        linarith
      · simp only [ratios,testVec,eval_sub,eval_scale,eval_basis]
        norm_num [lab,base,g,hpin]
      · simp only [ratios,testVec,eval_sub,eval_scale,eval_basis]
        norm_num [lab,base,g,hpin]
        linarith
    · rintro (i|⟨e,p,j⟩)
      · simp only [ratios,top,bot,eval_basis]
        exact ⟨_,hg i,hg i⟩
      · exact (gate_queries s x hx f g hg e p).mpr (hh e p).1 j

end
end Encoding

open Encoding

/-- The three finite types are chosen before the external parameter. -/
theorem compile_scheme {V E : Type} [Fintype V] [Fintype E] (s : SwitchLogic.Scheme V E) :
    ∃ (L W J : Type) (_ : Fintype L) (_ : Fintype W) (_ : Fintype J) (_ : Nonempty L)
      (D : ℕ → Tests L W J), AffineFamily D ∧ (∀ n, Good (D n)) ∧
      ∀ n, Solvable (D n) ↔ s.Model n := by
  let : Nonempty (Slots (Query V E)) := ⟨(.inl s.pin,false)⟩
  let : Nonempty (Labels (Query V E) (Bank V E) (V ⊕ Bool)) := ⟨.inl none⟩
  refine ⟨Slots (Query V E), Option (Bank V E),
    Bool ⊕ Labels (Query V E) (Bank V E) (V ⊕ Bool),
    inferInstance,inferInstance,inferInstance,inferInstance,
    fun n => extend (raw (ratios s n)),?_,fun n => raw_good (ratios s n),?_⟩
  · exact extend_affine _ (raw_affine (ratios s) (affine_test s) (fun _ => rfl) (fun _ => rfl))
  · intro n
    exact (extend_solves _).trans ((raw_solves _).trans (circuit s n))

end QPacket
