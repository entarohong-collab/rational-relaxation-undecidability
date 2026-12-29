import QPhysical
import QWallKeep
import QWallOnly
import QWallTight
import QWallBound

/-! All cuts are made by the same family of rational linear forms. -/
namespace QGrid
open QChart QPacket QCube QWall

variable {L W C J : Type} [Fintype L] [Fintype W] [Fintype C] [Fintype J]
    [DecidableEq L] [DecidableEq C] [DecidableEq J]

theorem walls (D : Tests L W J) (good : Good D) :
    Nonempty (Clip D C (Caps L W C J)) := by
  choose e he using good.2.1
  obtain ⟨M,hm,h⟩ := QWall.keep (C := C) D e he
  exact ⟨⟨wishes L W C J,plane D e M,h M le_rfl,QWall.tight D e M,
    QWall.only D e M,QWall.bounded D e M hm⟩⟩

theorem construct [Nonempty L] [Nonempty C] (D : Tests L W J) (good : Good D)
    (supply : ∀ u : Request C L (Aux L C) (Tasks L C J (Caps L W C J)), Nonempty (Book u)) :
    (∃ P : Label C → Physical L W C J, Exact D P) ↔ Solvable D := by
  constructor
  · rintro ⟨P,h⟩
    exact decode_exact D good P h
  · intro sol
    obtain ⟨A⟩ := walls (C := C) D good
    obtain ⟨B⟩ := supply (A.wants.request J)
    exact realize D good A B sol

end QGrid

