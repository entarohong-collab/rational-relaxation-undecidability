import QAmbient
import QWalls
import QAllocate
import Mathlib.Data.Fintype.Option

/-! The requests grow quadratically with the number of tail bits. Adding
one duplicate test increases the ambient dimension by two. -/
namespace QGrid
open QChart QCube QPacket QWall Fintype

def expense (m w j n : ℕ) :=
  (m + (m*n*2 + (n + (j + 2)))) * 2 +
    (m*n*(n+3) + ((m+w)*((n+2)*2) + j*((m+w+1)*2))) +
    ((m*n*2 + j*m)*2)

theorem price_bound (m w j n : ℕ) :
    expense m w j n ≤ expense m w j 1 * (n+1)^2 := by
  unfold expense
  ring_nf
  omega

theorem number_tasks (L W C J : Type) [Fintype L] [Fintype W] [Fintype C] [Fintype J] :
    card (Tasks L C J (Caps L W C J)) = expense (card L) (card W) (card J) (card C) := by
  simp [Tasks,Caps,Duty,Slot,Var,Pin,expense]

theorem layouts (L W J : Type) [Fintype L] [Fintype W] [Fintype J] :
    ∃ N, ∀ n : ℕ, N ≤ n → ∀ R : Type, ∀ [Fintype R],
    card R ≤ expense (card L) (card W) (card J) n →
    ∀ u : Request (Fin n) L (Aux L (Fin n)) R, Nonempty (Book u) := by
  obtain ⟨N,hN⟩ := allocate (expense (card L) (card W) (card J) 1)
  exact ⟨N, fun n hn R _ hk => hN n hn _ _ _ (hk.trans (price_bound _ _ _ _))⟩

def dimension (m w j n : ℕ) := (4*m+1)*n + (4*m + 2*j + w + 1)

set_option synthInstance.maxSize 1024 in
theorem dim_formula {L : Type} (l : L) (W C J : Type) [Fintype L] [Fintype W]
    [Fintype C] [Fintype J] [DecidableEq L] [DecidableEq W] [DecidableEq C] [DecidableEq J] :
    card (Dim l W C J) = dimension (card L) (card W) (card J) (card C) := by
  have h := Fintype.card_congr (Equiv.optionSubtypeNe (sel (.inl l) : Ix L W C J))
  rw [card_option] at h
  rw [card_sum]
  simp only [Ix,Mode,Bit,card_sum,card_prod,card_bool] at h
  unfold dimension
  ring_nf at h ⊢
  omega

theorem progression (m w j N : ℕ) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ n r : ℕ, N ≤ n ∧ r ≤ 4*m ∧ d = dimension m w (j+r) n := by
  let c := 4*m+1
  let b := 4*m+2*j+w+1
  refine ⟨b+c*(N+1)+4, by omega, ?_⟩
  intro d hd
  have hc : 0 < c := by omega
  let q := (d-b)/c
  let v := (d-b)%c
  have hv : v < c := Nat.mod_lt _ hc
  have ht : v+c*q = d-b := Nat.mod_add_div _ _
  have hq : N+1 ≤ q := (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; omega)
  by_cases even : v % 2 = 0
  · refine ⟨q,v/2,by omega,by omega,?_⟩
    have e : dimension m w (j+v/2) q = b + c*q + 2*(v/2) := by
      unfold b c dimension; ring
    omega
  · obtain ⟨n,hn⟩ : ∃ n, q = n+1 := ⟨q-1,by omega⟩
    refine ⟨n,(v+c)/2,by omega,by omega,?_⟩
    have e : dimension m w (j+(v+c)/2) n = b + c*n + 2*((v+c)/2) := by
      unfold b c dimension; ring
    rw [hn,mul_add,mul_one] at ht
    omega

end QGrid

