import QPrimaryCore

/-! Two rational rows with the same slopes in every use of a shared coordinate. -/
namespace QChart.PrimaryRows
open QCube QPacket

variable {L W C J : Type} [Fintype L] [Fintype W] (D : Tests L W J)
    (f : Bool → Vec L W ℚ)

def tail (s : Bool) (l : L) : ℚ := |(f s).a l| + 2 * |(f s).t l|

def front (ρ : ℚ) (s : Bool) (m : (L × C) ⊕ J) :=
  if mainSide s (auxType D m) then ρ else -ρ

def boost (ρ : ℚ) (s : Bool) : (L × C) ⊕ J → ℚ
  | .inl _ => 0
  | .inr j => if s = D.kind j then 0 else ρ + |dot (f s) (D.shift j)|

def main (ρ : ℚ) (s : Bool) : Row L W C J where
  base := fun _ => 0
  bit := fun m => match m with
    | .inl l => bits ((f s).a l) (tail f s l) 0
    | .inr n => bits (front D ρ s n) ρ (boost D f ρ s n)
  time := (f s).t
  lat := (f s).w

theorem same (ρ : ℚ) (s : Bool) : Coherent D (main (C := C) D f ρ s) := by
  constructor
  · intro m n i
    rfl
  · intro j k h
    change (if decide (s = D.kind j) then ρ else -ρ) =
      (if decide (s = D.kind k) then ρ else -ρ)
    rw [h]

theorem vec_main (ρ : ℚ) (s : Bool) : (main (C := C) D f ρ s).vec = f s := rfl

theorem choose_depth [Fintype J] (work : Works D f) :
    ∃ ρ : ℚ, 0 < ρ ∧ (∀ s l, ρ < tail f s l) ∧
      ∀ j, ρ < dot (f (D.kind j)) (D.shift j) := by
  let v : (Bool × L) ⊕ J → ℚ := Sum.elim (fun a => tail f a.1 a.2)
    (fun j => dot (f (D.kind j)) (D.shift j))
  have h : ∀ i, 0 < v i := by
    rintro (⟨s,l⟩ | j)
    · obtain ⟨_,a,b⟩ := work.2 l
      change 0 < |(f s).a l| + 2 * |(f s).t l|
      have hp : 0 < |(f s).t l| := by
        cases s
        · exact abs_pos.mpr a.1.ne'
        · exact abs_pos.mpr (neg_pos.mp b.1).ne
      linarith [abs_nonneg ((f s).a l)]
    · exact work.1 j
  obtain ⟨ρ,hρ,g⟩ := margin v h
  exact ⟨ρ,hρ,fun s l => g (.inl (s,l)),fun j => g (.inr j)⟩

variable [Fintype C] {ρ : ℚ}

omit [Fintype C] [Fintype L] [Fintype W] in
theorem front_abs (s : Bool) (m : (L × C) ⊕ J) (hp : 0 < ρ) :
    |front D ρ s m| = ρ := by
  unfold front
  split <;> simp [abs_of_pos hp]

omit [Fintype C] in
theorem boost_nonneg (s : Bool) (m : (L × C) ⊕ J) (hp : 0 < ρ) :
    0 ≤ boost D f ρ s m := by
  rcases m with m | j
  · exact le_rfl
  · simp only [boost]
    split
    · exact le_rfl
    · exact add_nonneg hp.le (abs_nonneg _)

theorem at_zero (s : Bool) (m : Mode L C J) (b : Cube C) (r : Bool) :
    score D (main D f ρ s) m b r 0 =
      lin ((main D f ρ s).bit m) b + if r then extra D (main D f ρ s) m else 0 := by
  simp [score,timer,main]

theorem on_even (s : Bool) (hp : 0 < ρ) (m : Mode L C J) (b : Cube C)
    (he : weight b % 2 = 0) : 0 ≤ score D (main D f ρ s) m b false 0 := by
  rw [at_zero]
  simp only [Bool.false_eq_true,↓reduceIte,add_zero]
  by_cases hz : zeroTail b
  · have heq := equal_bits b hz he
    rcases m with l|n
    · change 0 ≤ lin (bits ((f s).a l) (tail f s l) 0) b
      rw [head_only _ _ _ b hz heq, zero_mul]
    · change 0 ≤ lin (bits (front D ρ s n) ρ (boost D f ρ s n)) b
      rw [head_only _ _ _ b hz heq]
      exact mul_nonneg (boost_nonneg D f s n hp) (by cases b (.inl true) <;> simp [val])
  · rcases m with l|n
    · have sw : 0 ≤ tail f s l := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
      apply le_trans _ (lower ((f s).a l) _ 0 b sw le_rfl hz)
      unfold tail
      linarith [abs_nonneg ((f s).t l)]
    · apply le_trans _ (lower (front D ρ s n) _ _ b hp.le (boost_nonneg D f s n hp) hz)
      rw [front_abs D s n hp, sub_self]

theorem on_extra (s : Bool) (hp : 0 < ρ) (ht : ∀ s l, ρ < tail f s l)
    (hd : ∀ j, ρ < dot (f (D.kind j)) (D.shift j))
    (m : Mode L C J) (b : Cube C) (hc : Chart m b true) :
    0 ≤ score D (main D f ρ s) m b true 0 := by
  simp only [at_zero,↓reduceIte]
  rcases hc with h|h
  · contradiction
  rcases m with l|(⟨l,i⟩|j)
  · exact False.elim h
  · rcases h with rfl|rfl <;>
      change 0 ≤ lin (bits (if s then ρ else -ρ) ρ 0) _ + tail f s l <;>
      rw [at_peak] <;> cases s <;> simp <;> linarith [ht false l,ht true l]
  · change b = peak true at h
    subst b
    change 0 ≤ lin (bits (if decide (s = D.kind j) then ρ else -ρ) ρ
      (if s = D.kind j then 0 else ρ + |dot (f s) (D.shift j)|)) (peak (C := C) true) +
      dot (f s) (D.shift j)
    rw [at_peak]
    by_cases e : s = D.kind j
    · subst s
      simp
      linarith [hd j]
    · simp [e]
      linarith [neg_le_abs (dot (f s) (D.shift j))]

theorem owner (s : Bool) (m : (L × C) ⊕ J) (hp : 0 < ρ) :
    score D (main D f ρ s) (.inr m) (peak (mainSide s (auxType D m))) false 0 < 0 := by
  rw [at_zero]
  simp only [Bool.false_eq_true,↓reduceIte,add_zero]
  change lin (bits (front D ρ s m) ρ (boost D f ρ s m)) (peak (mainSide s (auxType D m))) < 0
  rw [at_peak]
  rcases m with h|j
  · cases s <;> simp [front,auxType,mainSide,boost,hp]
  · by_cases e : s = D.kind j <;> simp [front,auxType,mainSide,boost,e,hp]

variable [DecidableEq L]

theorem gate_score (s : Bool) (l : L) (b : Cube C) (z : ℤ) :
    score D (main D f ρ s) (.inl l) b false (Pi.single l z) =
      lin (bits ((f s).a l) (tail f s l) 0) b + (f s).t l * z := by
  simp [score,main,time_single]

theorem valid (s : Bool) (hp : 0 < ρ) (ht : ∀ s l, ρ < tail f s l)
    (hd : ∀ j, ρ < dot (f (D.kind j)) (D.shift j)) :
    Valid D (main (C := C) D f ρ s) := by
  refine ⟨same D f ρ s, ?_⟩
  rintro m b r t hc (⟨rfl,he,h⟩|⟨rfl,rfl⟩)
  · rcases h with rfl|h
    · exact on_even D f s hp m b he
    rcases m with l|n
    · obtain ⟨hz,z,hz',rfl⟩ := h
      rw [gate_score]
      have g := lower ((f s).a l) _ 0 b (hp.le.trans (ht s l).le) le_rfl hz
      unfold tail at *
      have h' : |(z:ℚ)| ≤ 2 := by exact_mod_cast hz'
      have k := mul_le_mul_of_nonneg_left h' (abs_nonneg ((f s).t l))
      rw [← abs_mul] at k
      linarith [neg_le_abs ((f s).t l * z)]
    · exact False.elim h
  · exact on_extra D f s hp ht hd m b hc

end QChart.PrimaryRows
