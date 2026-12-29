import QSample

/-! Full tests supply the restricted line tests needed in the decoding direction. -/
namespace QChart
open QCube QPacket

variable {L W C J : Type} [Fintype L] [Fintype W] [Fintype C] [DecidableEq L]
    [DecidableEq C]

theorem decode [Nonempty L] [Nonempty C] (D : Tests L W J) (good : Good D)
    (F : Label C → Row L W C J) (coh : ∀ i, Coherent D (F i))
    (ok : Right D F) : Solvable D :=
  decode_sampled D good F coh (fun m b r t h _ => ok m b r t h)

end QChart
