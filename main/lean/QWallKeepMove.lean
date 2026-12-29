import QWallKeepBits

/-! An ordinary projection and the exceptional displaced sign projection. -/
namespace QWall.Keeping
open QGrid QChart QCube QPacket

variable {L W C J : Type} [DecidableEq L] [DecidableEq C] [DecidableEq J]
    (D : Tests L W J) (e : J → W)

def clean (z : Ground L W C J) : Prop :=
  (∀ p, 0 ≤ y z p ∧ y z p ≤ room z p) ∧ ∀ j, eta D e z j = 0

def displaced (j : J) : Ground L W C J := point D (cal L C j) (peak true) true

theorem classify (m : Mode L C J) (b : Cube C) (r : Bool) (hc : Chart m b r) :
    clean D e (point D m b r) ∨ ∃ k, point D m b r = displaced D k := by
  rcases m with l|(a|j)
  · left
    constructor
    · rintro (k|w)
      · simpa [y,room,point] using box_if (l=k) (b (.inl false))
      · simp [y,room,point]
    · intro j
      simp [eta,point]
  · left
    constructor
    · rintro (k|w) <;> simp [y,room,point]
    · intro j
      simp [eta,point]
  · change r = false ∨ b = peak true at hc
    cases r
    · left
      constructor
      · rintro (k|w) <;> simp [y,room,point,Zval]
      · intro j
        simp [eta,point,Zval]
    · have hb : b = peak true := hc.resolve_left (by decide)
      exact .inr ⟨j,by subst b; rfl⟩

theorem tag_nn (m : Mode L C J) (b : Cube C) (r : Bool) (j : J) :
    0 ≤ point D m b r (dt j) := by
  rcases m with l|(a|k)
  · exact le_rfl
  · exact le_rfl
  · by_cases h : k = j <;> simp [point,h,limits]

theorem moved (j : J) (p : Var L W) : y (displaced (C := C) D j) p = comp D j p ∧
    room (displaced (C := C) D j) p = 0 := by
  cases p <;> simp [y,room,point,comp,displaced,cal,Zval]

theorem selector (j : J) (he : (D.shift j).w (e j) = 1 ∨ (D.shift j).w (e j) = -1) :
    eta D e (displaced (C := C) D j) j = 1 := by
  rcases he with h|h <;> simp [eta,displaced,point,Zval,h]

variable [Fintype L] [Fintype C] [Fintype J]

theorem paid (j : J) (i : C ⊕ Bool) : space (displaced (C := C) D j) i = 1 := by
  rcases i with c|(_|_)
  · simp only [space,displaced,up]
    simp [point,peak,Zval,cal]
  · simp only [space,displaced,tag]
    simp [peak,Zval]
  · simp only [space,displaced,zp]
    simp [point,peak,Zval]

omit [Fintype L] [Fintype C] in
theorem off (j k : J) (ne : k ≠ j) :
    tags (displaced (C := C) D k) - displaced (C := C) D k (dt j) = 1 := by
  unfold displaced
  rw [tag]
  simp [peak,point,Zval,ne]

end QWall.Keeping
