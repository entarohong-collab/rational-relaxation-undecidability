import QRoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! An integral time is zero if both signed tests pass with slack below one step. -/
namespace QChart.Reserved
open QCube QPacket

variable {L W C J : Type}

/-- Exactly the cases in which a particular pair is used to force a time to vanish. -/
def selected (d : Duty L C J) (r : Bool) : Mode L C J → Prop
  | .inl l => target d ≠ l
  | .inr (.inl h) => target d ≠ h.1 ∨ d.1 = .inl (h,r)
  | .inr (.inr j) => d.1 = .inr (j,target d)

def speed (C : Type) [Fintype C] : ℚ := 10 * ((Fintype.card (Bit C) : ℚ) + 1)

def signed [Fintype C] (d : Duty L C J) : ℚ :=
  if d.2 then -speed C else speed C

theorem speed_pos (C : Type) [Fintype C] : 0 < speed C := by unfold speed; positivity

variable [Fintype L] [Fintype W] [Fintype C] [DecidableEq L]

def Low (D : Tests L W J) (d : Duty L C J) (F : Row L W C J) : Prop :=
  ∀ m b r t, Chart m b r → selected d r m →
    score D F m b r t < speed C + signed d * (t (target d) : ℚ)

omit [DecidableEq L] in
private theorem pin_zero (D : Tests L W J) (P : Duty L C J → Row L W C J)
    (low : ∀ d, Low D d (P d)) (m : Mode L C J) (b : Cube C) (r : Bool)
    (t : L → ℤ) (ch : Chart m b r) (ok : ∀ d, 0 ≤ score D (P d) m b r t)
    (p : Pin L C J) (sel : ∀ u, selected (p,u) r m) (k : L)
    (tk : ∀ u, target (p,u) = k) : t k = 0 := by
  have pos (u : Bool) := lt_of_le_of_lt (ok (p,u)) (low (p,u) m b r t ch (sel u))
  have h₁ := pos false
  have h₂ := pos true
  simp only [tk, signed, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
  have s := speed_pos C
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have ht : (t k : ℚ) ≤ -1 := by exact_mod_cast (show t k ≤ -1 by omega)
    linarith only [h₁,mul_le_mul_of_nonneg_left ht s.le]
  · have ht : (1:ℚ) ≤ t k := by exact_mod_cast (show 1 ≤ t k by omega)
    linarith only [h₂,mul_le_mul_of_nonneg_left ht s.le]

theorem assemble [Nonempty C] (D : Tests L W J) (Q : ℤ)
    (P : Duty L C J → Row L W C J)
    (sw : Duty L C J → L → Label C) (ax : Duty L C J → Aux L C → Label C)
    (h : ∀ d, Valid D (P d) ∧ Reject D Q (P d) (sw d) (ax d) ∧ Low D d (P d)) :
    Reserve D Q P sw ax := by
  refine ⟨fun d => ⟨(h d).1,(h d).2.1⟩, ?_⟩
  intro m b r t ch ok
  have z := pin_zero D P (fun d => (h d).2.2) m b r t ch ok
  rcases m with l | (⟨l,j⟩ | ν)
  · intro k ne
    obtain ⟨j⟩ := ‹Nonempty C›
    exact z (.inl ((k,j),false)) (fun _ => ne) k (fun _ => rfl)
  · change t = 0
    funext k
    apply z (.inl ((k,j),r)) _ k (fun _ => rfl)
    intro u
    by_cases e : k = l
    · subst k
      exact .inr rfl
    · exact .inl e
  · change t = 0
    funext k
    exact z (.inr (ν,k)) (fun _ => rfl) k (fun _ => rfl)

/- A single integral coordinate of the shift suffices to cancel any time and
first-bit contribution. Other shifts will be handled by private weights. -/
omit [Fintype L] [Fintype C] [DecidableEq L] in
theorem cancel (D : Tests L W J) (tag : ∀ j, ∃ w, (D.shift j).w w = 1 ∨
    (D.shift j).w w = -1) (j : J) (b : ℚ) :
    ∃ g : W → ℚ, (∑ i, g i * ((D.shift j).w i : ℚ)) = -b := by
  classical
  obtain ⟨w,h⟩ := tag j
  refine ⟨fun i => if i = w then -b * ((D.shift j).w w : ℚ) else 0, ?_⟩
  rw [Finset.sum_eq_single w]
  · rcases h with e|e <;> simp [e]
  · intro i _ ne
    simp [ne]
  · simp

end QChart.Reserved
