import QFamily
import QPrimitive
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Six tests with one comparison and one latent coordinate. -/
namespace QDemo
open QPacket

private def triple {K : Type} (a t y : K) : Vec Unit Unit K :=
  ⟨fun _ => a, fun _ => t, fun _ => y⟩

/-- The first three displacements are tested by F and the last three by G. -/
def D (n : ℕ) : Tests Unit Unit (Fin 6) where
  kind := ![false, false, false, true, true, true]
  shift := ![triple 0 0 (-1), triple (-1) (-(n : ℤ)) 1, triple 1 ((n : ℤ) + 1) 1,
             triple 0 0 1, triple 1 0 (-1), triple (-1) (-1) (-1)]

private theorem readSigns {n : ℕ} {f : Bool → Vec Unit Unit ℚ} (h : Signs (D n) f) :
    Window n (-(f false).a ()) ((f false).t ()) ∧
    Window 0 ((f true).a ()) (-(f true).t ()) := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have h₅ := h 5
  norm_num [D, dot, triple] at h₀ h₁ h₂ h₃ h₄ h₅
  unfold Window
  norm_num
  constructor
  · exact ⟨by linarith only [h₀,h₁,h₂], by linarith only [h₀,h₁],
      by linarith only [h₀,h₂]⟩
  · exact ⟨by linarith only [h₃,h₄,h₅], by linarith only [h₃,h₄],
      by linarith only [h₃,h₅]⟩

theorem good (n : ℕ) : Good (D n) := by
  refine ⟨⟨0,3,rfl,rfl,?_⟩,?_,?_,?_⟩
  · intro f
    norm_num [D, dot, triple]
  · intro j
    refine ⟨(),?_⟩
    fin_cases j <;> simp [D,triple]
  · intro f h i
    cases i
    simpa [D,triple] using h 3
  · intro f h i
    cases i
    obtain ⟨⟨p,e,_⟩,⟨q,g,_⟩⟩ := readSigns h
    have nn := mul_nonneg (Nat.cast_nonneg (α := ℚ) n) p.le
    exact ⟨neg_pos.mp (nn.trans_lt e),p,by simpa using g,neg_pos.mp q⟩

private theorem window_unique {m n : ℕ} {a b : ℚ}
    (h : Window m a b) (g : Window n a b) : m = n := by
  have le {j k : ℕ} (p : Window j a b) (q : Window k a b) : j ≤ k := by
    by_contra! bad
    have hk : (k : ℚ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt bad
    exact (not_le_of_gt (p.2.1.trans q.2.2)) (mul_le_mul_of_nonneg_right hk p.1.le)
  exact Nat.le_antisymm (le h g) (le g h)

/-- The two open unit intervals must be the same. -/
theorem solves (n : ℕ) : Solvable (D n) ↔ n = 0 := by
  constructor
  · rintro ⟨f,h,w⟩
    obtain ⟨p,q⟩ := readSigns h
    obtain ⟨m,r,s⟩ := w ()
    exact (window_unique p r).trans (window_unique s q)
  · rintro rfl
    refine ⟨fun s => if s then triple 4 (-8) 2 else triple (-4) 8 (-2),?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [D,dot,triple]
    · intro l
      exact ⟨0,by norm_num [Window,triple],by norm_num [Window,triple]⟩

open QGrid QGrid.Indexing QChart

private theorem fixed_a (n : ℕ) (j : Fin 6) : ((D n).shift j).a = ((D 0).shift j).a := by
  fin_cases j <;> rfl

private theorem fixed_w (n : ℕ) (j : Fin 6) : ((D n).shift j).w = ((D 0).shift j).w := by
  fin_cases j <;> rfl

private theorem displacement (n : ℕ) (j : Fin 6) :
    ((D n).shift j).t () = ((D 0).shift j).t () + Q21.step 1 2 n j := by
  fin_cases j <;> norm_num [D,triple,Q21.step]
  omega

variable (C : Type) [Fintype C] [DecidableEq C]

/-- All spatial coordinates are fixed, including those carrying the latent tag. -/
private theorem fixed_ground (n : ℕ) (u : Entry Unit C (Fin 6)) :
    point (D n) u.layer u.bits u.moved = point (D 0) u.layer u.bits u.moved := by
  funext i
  rcases i with m|⟨k,v⟩|⟨h,i⟩|c|e|j|w
  · rfl
  · rcases u.layer with k'|h|j <;> simp [point,fixed_a n]
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases u.layer with k'|h|j <;> simp [point,fixed_w n]

/-- Shift the two displaced second peaks, leaving their entire ground data unchanged. -/
theorem opposite_time :
    Q21.Opposite (fun n => item (D n) () (C := C)) := by
  classical
  refine ⟨shifted Unit C 1, shifted Unit C 2, .inr (), ?_, ?_⟩
  · intro h
    exact (by decide : (1 : Fin 6) ≠ 2)
      (Sum.inr.inj (Sum.inr.inj (congrArg Entry.layer h)))
  intro n u j
  rcases j with i|⟨⟩
  · simp only [item,dropAt,Sum.elim_inl,Sum.inl_ne_inr,↓reduceIte,add_zero,
      fixed_ground C n]
  · simp only [item,dropAt,Sum.elim_inr,↓reduceIte,Q21.step,shifted_iff]
    rcases u.layer with l|h|j
    · simp [times,cal]
    · simp [times,cal]
    · cases u.moved
      · simp [times,Zval]
      · simp [times,Zval,cal,displacement n,Q21.step,add_assoc]

theorem enumerate_time :
    ∃ x : ℕ → Entry Unit C (Fin 6) → Dim () Unit C (Fin 6) → ℤ,
      Q21.Opposite x ∧ (∀ n, Function.Injective (x n)) ∧
      ∀ n, Set.range (x n) = Reduced (D n) () C :=
  ⟨fun n => item (D n) (), opposite_time C, fun n => distinct (D n) (good n) (),
    fun n => all_points (D n) ()⟩

/-- Fixed enumerations of the entries and coordinates give a primitive recursive table. -/
theorem primitive_time {N d : ℕ} (g : Entry Unit C (Fin 6) ≃ Fin N)
    (e : Dim () Unit C (Fin 6) ≃ Fin d) :
    Primrec (fun n i => Q21.coords e (item (D n) () (g.symm i))) :=
  Q21.list_primitive (Q21.opposite_reindex g e _ (opposite_time C))

end QDemo
