import QMapEval

/-! Restriction of a physical row and gluing of compatible charts. -/
namespace QGrid
open QChart QCube QPacket Coordinates

variable {L W C J : Type} (D : Tests L W J)

/-- A tail address can be read in any auxiliary layer. The first sign bit
can be read in any layer of the same type. -/
private def repCoeffs (F : Row L W C J) (pick : Bool → J) : Ix L W C J → ℚ
  | .inl m => F.base m
  | .inr (.inl (l,i)) => F.bit (.inl l) i
  | .inr (.inr (.inl (h,b))) => F.bit (.inr (.inl h)) (.inl b)
  | .inr (.inr (.inr (.inl c))) => F.bit (cal L C (pick false)) (.inr c)
  | .inr (.inr (.inr (.inr (.inl u)))) => F.bit (cal L C (pick u)) (.inl false)
  | .inr (.inr (.inr (.inr (.inr (.inl j))))) => F.bit (cal L C j) (.inl true)
  | .inr (.inr (.inr (.inr (.inr (.inr w))))) => F.lat w

private theorem unpack (F : Row L W C J) (coh : Coherent D F)
    (pick : Bool → J) (rep : ∀ b, D.kind (pick b) = b) :
    restrictRow D (repCoeffs F pick) F.time = F := by
  have e : (fun m i => repCoeffs F pick (address D m i)) = F.bit := by
    funext m i
    rcases m with l | h | j
    · rfl
    · cases i with
      | inl u => rfl
      | inr c => exact coh.1 (.inr (pick false)) (.inl h) c
    · rcases i with (u | c)
      · cases u with
        | false => exact coh.2 (pick (D.kind j)) j (rep (D.kind j))
        | true => rfl
      · exact coh.1 (.inr (pick false)) (.inr j) c
  unfold restrictRow
  rw [e]
  rfl

variable [Fintype L] [Fintype W] [Fintype C] [Fintype J]
    [DecidableEq L] [DecidableEq C] [DecidableEq J]

theorem phys_to_chart (P : Physical L W C J) :
    ∃ F : Row L W C J, Coherent D F ∧ F.time = P.2 ∧
      ∀ m b r t, slack P (point D m b r) (times D m r t) = score D F m b r t := by
  classical
  let c : Ix L W C J → ℚ := fun i => P.1 (Pi.single i 1)
  refine ⟨restrictRow D c P.2, consistent _ _ _, rfl, ?_⟩
  intro m b r t
  have e : P.1 = fromCoeffs c := by
    apply AddMonoidHom.ext
    intro z
    exact expand P.1 z
  have same : P = (fromCoeffs c, P.2) := Prod.ext e rfl
  exact (congrArg (fun p => slack p (point D m b r) (times D m r t)) same).trans
    (eval_row D c P.2 m b r t)

theorem chart_to_phys (good : Good D) (F : Row L W C J) (coh : Coherent D F) :
    ∃ P : Physical L W C J, P.2 = F.time ∧
      ∀ m b r t, slack P (point D m b r) (times D m r t) = score D F m b r t := by
  obtain ⟨i,j,hi,hj,_⟩ := good.1
  let pick (s : Bool) := if s then j else i
  have rep (s : Bool) : D.kind (pick s) = s := by
    cases s
    · exact hi
    · exact hj
  refine ⟨(fromCoeffs (repCoeffs F pick), F.time), rfl, ?_⟩
  intro m b r t
  rw [eval_row, unpack D F coh pick rep]

end QGrid
