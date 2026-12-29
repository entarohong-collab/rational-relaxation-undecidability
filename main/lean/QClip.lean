import QGrid
import QRoles

/-! A projection certificate. Every projection row can be charged to an odd label
    and its extra term vanishes on the whole time fiber at that label. -/
namespace QGrid
open QChart QCube QPacket

variable {L W C J R : Type}

structure Wishes (L C R : Type) where
  gc : R → L → Option (Bit C × Bool)
  tc : R → Option (C × Bool)
  pc : R → Aux L C → Bool

variable [Fintype L] [Fintype C] [Fintype J]
  [DecidableEq L] [DecidableEq C] [DecidableEq J]

def Marks (D : Tests L W J) (u : Wishes L C R) (i : R)
    (m : Mode L C J) (b : Cube C) : Prop :=
  match m with
  | .inl l => obey b (u.gc i l)
  | .inr a => obey (fun j => b (.inr j)) (u.tc i) ∧
    ∀ j, b (.inl j) = u.pc i (auxType D a)

structure Clip (D : Tests L W J) (C R : Type) [Fintype C] [DecidableEq C] where
  wants : Wishes L C R
  g : R → Band L W C J
  keep : ∀ (m : Mode L C J) (b : Cube C) (r : Bool), Chart m b r →
    ∀ i, 0 ≤ g i (point D m b r)
  tight : ∀ i (m : Mode L C J) (b : Cube C), Marks D wants i m b →
    g i (point D m b false) = 0
  only : ∀ z, World z → (∀ i, 0 ≤ g i z) →
    ∃ (m : Mode L C J) (b : Cube C) (r : Bool), Chart m b r ∧ z = point D m b r
  bounded : ∃ K : ℤ, 0 ≤ K ∧ ∀ z N, World z → 1 ≤ N → (∀ i, -N ≤ g i z) →
    ∀ x, |z x| ≤ K * N

abbrev Tasks (L C J R : Type) := R ⊕ Duty L C J

def Wishes.request (u : Wishes L C R) (J : Type) :
    Request C L (Aux L C) (Tasks L C J R) where
  sw := Sum.elim u.gc prescribe
  tail := Sum.elim u.tc (fun _ => none)
  pair := Sum.elim u.pc (fun _ _ => false)
  side := mainSide
  split := by
    rintro (a|(_|_)) <;> simp [mainSide]

end QGrid

