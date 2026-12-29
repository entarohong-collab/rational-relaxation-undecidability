import QResult
import Mathlib.Data.Nat.Log

/-! Explicit sufficient dimensions for a prescribed positive arithmetic scheme. -/
namespace Q21
open QPacket QPacket.Encoding QCube QChart QGrid QWall Fintype

set_option synthInstance.maxSize 1024

namespace Threshold

/-- The largest price at tail size one over all duplicate counts. -/
def load (m w h : ℕ) := expense m w (h + 4*m) 1

/-- Starting dimension with a prescribed minimum tail size. -/
def start (m w h N : ℕ) := (4*m + 2*h + w + 1) + (4*m + 1)*(N+1) + 4

/-- The explicit witness in the residue progression, with its parameters retained. -/
private theorem cover (m w h N d : ℕ) (hd : start m w h N ≤ d) :
    ∃ n r : ℕ, N ≤ n ∧ r ≤ 4*m ∧ d = dimension m w (h+r) n := by
  let c := 4*m+1
  let b := 4*m+2*h+w+1
  change b+c*(N+1)+4 ≤ d at hd
  have hc : 0 < c := by omega
  let q := (d-b)/c
  let v := (d-b)%c
  have hv : v < c := Nat.mod_lt _ hc
  have ht : v+c*q = d-b := Nat.mod_add_div _ _
  have hq : N+1 ≤ q := (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; omega)
  by_cases even : v % 2 = 0
  · refine ⟨q,v/2,by omega,by omega,?_⟩
    have e : dimension m w (h+v/2) q = b + c*q + 2*(v/2) := by
      unfold b c dimension; ring
    omega
  · obtain ⟨n,hn⟩ : ∃ n, q = n+1 := ⟨q-1,by omega⟩
    refine ⟨n,(v+c)/2,by omega,by omega,?_⟩
    have e : dimension m w (h+(v+c)/2) n = b + c*n + 2*((v+c)/2) := by
      unfold b c dimension; ring
    rw [hn,mul_add,mul_one] at ht
    omega

private theorem worst (m w h r : ℕ) (hr : r ≤ 4*m) :
    expense m w (h+r) 1 ≤ load m w h := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
  unfold load expense
  rw [ht]
  ring_nf
  omega

/-- A single numerical test suffices for all larger tail sizes. -/
theorem grows {M N : ℕ} (base : 6 ≤ N) (fit : M * (N+1)^2 ≤ 2^(N-6))
    (a : ℕ) (ha : N ≤ a) : M * (a+1)^2 ≤ 2^(a-6) := by
  induction a, ha using Nat.le_induction with
  | base => exact fit
  | succ n hn ih =>
    have sq : (n.succ+1)^2 ≤ (n+1)^2 * 2 := by
      have h : 2 ≤ n := by omega
      have h' := Nat.pow_le_pow_left h 2
      rw [Nat.succ_eq_add_one]
      ring_nf at h' ⊢
      omega
    calc
      _ ≤ M * (n+1)^2 * 2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left M sq
      _ ≤ 2^(n-6) * 2 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [← pow_succ,show n-6+1 = n.succ-6 by omega]

private theorem log_square (p : ℕ) : (2*p+17)^2 ≤ 2^(p+9) := by
  induction p with
  | zero => decide
  | succ p ih =>
    calc
      _ ≤ (2*p+17)^2 * 2 := by ring_nf; omega
      _ ≤ 2^(p+9) * 2 := Nat.mul_le_mul_right _ ih
      _ = _ := (Nat.pow_succ _ _).symm

theorem log_fit (M : ℕ) :
    M * (2 * Nat.log 2 M + 16 + 1)^2 ≤ 2^(2 * Nat.log 2 M + 16 - 6) := by
  have hm : M ≤ 2^(Nat.log 2 M + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  let p := Nat.log 2 M
  have h := Nat.mul_le_mul hm (log_square p)
  rw [← pow_add, show p + 1 + (p + 9) = 2*p + 16 - 6 by omega] at h
  exact h

theorem linear_fit (M : ℕ) : M * (M+16+1)^2 ≤ 2^(M+16-6) :=
  (Nat.mul_le_mul_right ((M+17)^2) (show M ≤ M+2 by omega)).trans
    (Allocation.available M)

theorem explicit_tests {L W J : Type} [Fintype L] [Fintype W] [Fintype J] [Nonempty L]
    (P : ℕ → Prop) (D : ℕ → Tests L W J) (good : ∀ n, Good (D n)) (mv : Moves D)
    (fixed : ∃ j, ∀ n, (D n).shift j = (D 0).shift j)
    (hn : ∀ n, Solvable (D n) ↔ P n) (N d : ℕ) (base : 6 ≤ N)
    (fit : load (card L) (card W) (card J) * (N+1)^2 ≤ 2^(N-6))
    (hd : start (card L) (card W) (card J) N ≤ d) :
    ∃ (k t : ℕ) (x : ℕ → Table d t), Sharp P k x := by
  classical
  obtain ⟨a,r,ha,hr,hdim⟩ := cover _ _ _ _ _ hd
  obtain ⟨E,em,eg,ee⟩ := duplicate D good mv fixed r
  have dim : d = dimension (card L) (card W) (card (J ⊕ Fin r)) a := by
    rw [card_sum,card_fin]
    exact hdim
  rw [dim]
  obtain ⟨p,rfl⟩ : ∃ p, a = p + 6 := ⟨a-6, by omega⟩
  apply from_tests P E eg em (fun n => (ee n).trans (hn n)) (p+6) (by omega)
  intro u
  apply allocate_of_card p _ u
  rw [number_tasks,card_sum,card_fin,card_fin]
  apply (price_bound _ _ _ _).trans
  apply (Nat.mul_le_mul_right _ (worst _ _ _ r hr)).trans
  exact grows base fit (p+6) ha

variable {V E : Type}

private abbrev SignIndex (V E : Type) :=
  Bool ⊕ Labels (Query V E) (Bank V E) (V ⊕ Bool)

private def pinTest (b : Bool) : SignIndex V E :=
  .inr (.inr (.inl (.inr b)))

open scoped Classical in
private theorem pin_change (s : SwitchLogic.Scheme V E) (n : ℕ) (p : Bool) (w : Bank V E) :
    testVec s n (.inr p) w = testVec s 0 (.inr p) w +
      if w = base then (if p then (n : ℤ) else -(n : ℤ)) else 0 := by
  classical
  by_cases e : w = base
  · subst w
    cases p <;> simp [testVec,basis,lab,base]
    ring
  · cases p <;> simp [testVec,basis,e]

private theorem shifts (s : SwitchLogic.Scheme V E) :
    Moves (fun n => extend (raw (ratios s n))) := by
  classical
  refine ⟨pinTest false,pinTest true,some base,by simp [pinTest],?_⟩
  rintro n (c|u|(v|p)|⟨l,t,m,d⟩)
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro w
    simp [Q21.step,pinTest,extend]
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro w
    simp only [Q21.step,pinTest,Sum.inr.injEq,reduceCtorEq,↓reduceIte,ite_self,add_zero]
    rfl
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro w
    simp only [Q21.step,pinTest,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,↓reduceIte,ite_self,add_zero]
    rfl
  · refine ⟨rfl,rfl,rfl,?_⟩
    rintro (_|w)
    · simp only [reduceCtorEq,↓reduceIte,add_zero]
      rfl
    · change testVec s n (.inr p) w = testVec s 0 (.inr p) w + _
      cases p
      · simpa [pinTest,Q21.step] using pin_change s n false w
      · simpa [pinTest,Q21.step] using pin_change s n true w
  · cases m <;> cases d <;> refine ⟨rfl,rfl,rfl,?_⟩ <;> intro w <;>
      simp only [Q21.step,pinTest,Sum.inr.injEq,reduceCtorEq,↓reduceIte,ite_self,add_zero] <;> rfl

def slots (v e : ℕ) := 2*(v+6*e)
def axes (v e : ℕ) := v+6*e+2
def tests (v e : ℕ) := 17*(v+6*e)+v+5

private theorem counts [Fintype V] [Fintype E] :
    card (Slots (Query V E)) = slots (card V) (card E) ∧
    card (Option (Bank V E)) = axes (card V) (card E) ∧
    card (SignIndex V E) = tests (card V) (card E) := by
  simp only [SignIndex, Labels, Bank, Query, Slots, Port, card_sum, card_option, card_prod,
    card_bool, slots, axes, tests]
  omega

end Threshold

open Threshold

def schemeExpense (v e : ℕ) := Threshold.load (slots v e) (axes v e) (tests v e)
def schemeStart (v e N : ℕ) := Threshold.start (slots v e) (axes v e) (tests v e) N
def schemeThreshold (v e : ℕ) := schemeStart v e (schemeExpense v e + 16)
def schemeLogThreshold (v e : ℕ) := schemeStart v e (2 * Nat.log 2 (schemeExpense v e) + 16)

variable {V E : Type} [Fintype V] [Fintype E]

/-- Any certified tail size works, including a smaller size checked for a concrete circuit. -/
theorem sharp_of_scheme_at (s : SwitchLogic.Scheme V E) (N d : ℕ) (base : 6 ≤ N)
    (fit : schemeExpense (card V) (card E) * (N+1)^2 ≤ 2^(N-6))
    (hd : schemeStart (card V) (card E) N ≤ d) :
    ∃ (k t : ℕ) (x : ℕ → Table d t), Sharp s.Model k x := by
  let : Nonempty (Slots (Query V E)) := ⟨(.inl s.pin,false)⟩
  let : Nonempty (Labels (Query V E) (Bank V E) (V ⊕ Bool)) := ⟨.inl none⟩
  obtain ⟨eqL,eqW,eqJ⟩ := counts (V:=V) (E:=E)
  unfold schemeExpense at fit
  unfold schemeStart at hd
  rw [← eqL,← eqW,← eqJ] at fit hd
  refine explicit_tests s.Model (fun n => extend (raw (ratios s n)))
    (fun n => raw_good (ratios s n)) (shifts s) ⟨.inl false, fun _ => rfl⟩ ?_ N d base fit hd
  intro n
  exact (extend_solves _).trans ((raw_solves _).trans (circuit s n))

theorem sharp_of_scheme (s : SwitchLogic.Scheme V E) (d : ℕ)
    (hd : schemeThreshold (card V) (card E) ≤ d) :
    ∃ (k N : ℕ) (x : ℕ → Table d N), Sharp s.Model k x :=
  sharp_of_scheme_at s (schemeExpense (card V) (card E) + 16) d (by omega) (linear_fit _) hd

theorem sharp_of_scheme_log (s : SwitchLogic.Scheme V E) (d : ℕ)
    (hd : schemeLogThreshold (card V) (card E) ≤ d) :
    ∃ (k N : ℕ) (x : ℕ → Table d N), Sharp s.Model k x :=
  sharp_of_scheme_at s (2 * Nat.log 2 (schemeExpense (card V) (card E)) + 16) d
    (by omega) (log_fit _) hd

end Q21
