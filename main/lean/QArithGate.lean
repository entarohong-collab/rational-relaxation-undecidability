import QArithWindows

/-! Two open comparisons characterize each positive arithmetic equation. -/
namespace QPacket.Encoding

def idx (low : Bool) (x : ℕ) := if low then x - 1 else x

def Gate (m low : Bool) (x y z : ℕ) (u v w : ℚ) : Prop :=
  Window (idx low x) v u ∧ Window (idx low y) w (if m then v else u) ∧
  Window (idx low z) (if m then w else v + w) u

theorem read_gate {m : Bool} {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (g : ∀ p, ∃ u v w, Gate m p x y z u v w) :
    z = SwitchLogic.«calc» m x y := by
  have upper : SwitchLogic.«calc» m x y < z+1 := by
    obtain ⟨u,v,w,h₁,h₂,h₃⟩ := g false
    have hu := h₁.1
    have aux : (SwitchLogic.«calc» m x y : ℚ) * u < ((z : ℚ)+1)*u := by
      cases m
      · simp only [SwitchLogic.«calc», Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
        change Window y w u at h₂
        change Window z (v+w) u at h₃
        have h : Window x v u := h₁
        linarith only [h.2.1,h₂.2.1,h₃.2.2]
      · simp only [SwitchLogic.«calc», ↓reduceIte, Nat.cast_mul]
        change Window y w v at h₂
        change Window z w u at h₃
        have h : Window x v u := h₁
        linarith only [mul_le_mul_of_nonneg_left h.2.1.le (Nat.cast_nonneg y),h₂.2.1,h₃.2.2]
    exact_mod_cast (lt_of_mul_lt_mul_right aux hu.le)
  have lower : z-1 < SwitchLogic.«calc» m x y := by
    obtain ⟨u,v,w,h₁,h₂,h₃⟩ := g true
    have hu := h₁.1
    have aux : ((z-1 : ℕ) : ℚ)*u < (SwitchLogic.«calc» m x y : ℚ)*u := by
      simp only [idx, ↓reduceIte, Window, Nat.cast_sub hx, Nat.cast_sub hy,
        Nat.cast_one, sub_add_cancel] at h₁ h₂ h₃
      cases m
      · simp only [SwitchLogic.«calc», Bool.false_eq_true, ↓reduceIte, Nat.cast_add] at *
        linarith only [h₁.2.2,h₂.2.2,h₃.2.1]
      · simp only [SwitchLogic.«calc», ↓reduceIte, Nat.cast_mul] at *
        linarith only [mul_le_mul_of_nonneg_left h₁.2.2.le (Nat.cast_nonneg y),h₂.2.2,h₃.2.1]
    exact_mod_cast (lt_of_mul_lt_mul_right aux hu.le)
  omega

private theorem around (a : ℕ) (ha : 0 < a) (δ : ℚ) (p : Bool)
    (d : 0 < δ) (d' : δ < 1) :
    Window (idx p a) ((a : ℚ) + if p then -δ else δ) 1 := by
  cases p <;> simp [Window,idx,Nat.cast_sub ha] <;> constructor <;> linarith

theorem make_gate (m low : Bool) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ∃ u v w : ℚ, Gate m low x y (SwitchLogic.«calc» m x y) u v w ∧
      0 < u ∧ 0 < v ∧ 0 < w := by
  let δ : ℚ := 1 / (4*((x : ℚ)+y+1))
  have d : 0 < δ := by unfold δ; positivity
  have eq : δ * (4*((x : ℚ)+y+1)) = 1 := by unfold δ; field_simp
  have xx : (1:ℚ) ≤ x := by exact_mod_cast hx
  have yy : (1:ℚ) ≤ y := by exact_mod_cast hy
  have dx := mul_le_mul_of_nonneg_left xx d.le
  have dy := mul_le_mul_of_nonneg_left yy d.le
  have d' : δ < 1 := by linarith
  let v := (x : ℚ) + if low then -δ else δ
  let r := (y : ℚ) + if low then -δ else δ
  have hv : Window (idx low x) v 1 := around x hx δ low d d'
  have hr : Window (idx low y) r 1 := around y hy δ low d d'
  have vp := num_pos hv
  have rp := num_pos hr
  cases m
  · refine ⟨1,v,r,⟨hv,hr,?_⟩,one_pos,vp,rp⟩
    change Window (idx low (x+y)) (v+r) 1
    have hxy : 1 ≤ x+y := by omega
    cases low <;> simp [v,r,Window,idx,Nat.cast_sub hxy] <;> constructor <;> linarith
  · have prod : Window (idx low y) (r*v) v := by
      have a := mul_lt_mul_of_pos_right hr.2.1 vp
      have b := mul_lt_mul_of_pos_right hr.2.2 vp
      simp only [mul_one] at a b
      exact ⟨vp,a,b⟩
    refine ⟨1,v,r*v,⟨hv,prod,?_⟩,one_pos,vp,mul_pos rp vp⟩
    change Window (idx low (x*y)) (r*v) 1
    have hxy : 1 ≤ x*y := Nat.mul_pos hx hy
    have dd := mul_lt_mul_of_pos_left d' d
    have pos := mul_pos d d
    cases low <;> simp [v,r,Window,idx,Nat.cast_sub hxy] <;> constructor <;>
      linarith only [d,dd,pos,dx,dy,eq]

end QPacket.Encoding
