import QArithMargin
import Mathlib.Tactic.Choose

/-! Compilation of a finite collection of latent ratio comparisons. -/

namespace QPacket.Encoding
noncomputable section
open scoped Classical

variable {W I S : Type}

def basis (i : I) (j : I) : ℤ := if j = i then 1 else 0

def eval [Fintype W] (f : W → ℚ) (v : W → ℤ) : ℚ := ∑ i, f i * (v i : ℚ)

@[simp] theorem eval_basis [Fintype W] (f : W → ℚ) (i : W) :
    eval f (basis i) = f i := by
  simp [eval,basis,mul_ite]

@[simp] theorem eval_add [Fintype W] (f : W → ℚ) (x y : W → ℤ) :
    eval f (x+y) = eval f x + eval f y := by
  simp [eval,mul_add,Finset.sum_add_distrib]

@[simp] theorem eval_sub [Fintype W] (f : W → ℚ) (x y : W → ℤ) :
    eval f (x-y) = eval f x - eval f y := by
  simp [eval,mul_sub,Finset.sum_sub_distrib]

@[simp] theorem eval_scale [Fintype W] (f : W → ℚ) (n : ℤ) (x : W → ℤ) :
    eval f (n • x) = (n : ℚ) * eval f x := by
  simp only [eval,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

structure Ratios (I W S : Type) where
  test : S → W → ℤ
  num : I → Bool → W → ℤ
  den : I → Bool → W → ℤ

abbrev Slots (I : Type) := I × Bool
abbrev Labels (I W S : Type) := W ⊕ S ⊕ (Slots I × Bool × Bool × Bool)

def possible [Fintype W] (D : Ratios I W S) : Prop :=
  ∃ f g : W → ℚ, (∀ w, 0 < f w) ∧ (∀ j, 0 < eval g (D.test j)) ∧
    ∀ i, Same (eval f (D.num i false)) (eval f (D.den i false))
      (eval g (D.num i true)) (eval g (D.den i true))

private def diff {L : Type} (x y : Vec L W ℤ) : Vec L W ℤ :=
  ⟨x.a - y.a, x.t - y.t, x.w - y.w⟩

private def latent (L : Type) (u : W → ℤ) : Vec L W ℤ := ⟨0,0,u⟩

private def numAx (l : Slots I) (b : Bool) : Vec (Slots I) W ℤ :=
  ⟨if b then basis l else -(basis l),0,0⟩

private def denAx (l : Slots I) (b : Bool) : Vec (Slots I) W ℤ :=
  ⟨0,if b then -(basis l) else basis l,0⟩

private def pos (l : Slots I) (b : Bool) := if b then !l.2 else l.2

private def command (D : Ratios I W S) (l : Slots I) (b : Bool) : Bool → Bool → Vec (Slots I) W ℤ
  | false,false => numAx l b
  | false,true => denAx l b
  | true,false =>
    if pos l b then diff (numAx l b) (latent _ (D.num l.1 b))
    else diff (latent _ (D.num l.1 b)) (numAx l b)
  | true,true =>
    if pos l b then diff (latent _ (D.den l.1 b)) (denAx l b)
    else diff (denAx l b) (latent _ (D.den l.1 b))

def raw (D : Ratios I W S) : Tests (Slots I) W (Labels I W S) where
  kind := Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun z => z.2.1)
  shift := Sum.elim (fun w => latent _ (basis w)) (Sum.elim
    (fun j => latent _ (D.test j)) fun z => command D z.1 z.2.1 z.2.2.1 z.2.2.2)

theorem raw_affine (D : ℕ → Ratios I W S)
    (ht : ∀ n j w, (D n).test j w = (D 0).test j w +
      (n : ℤ) * ((D 1).test j w - (D 0).test j w))
    (hn : ∀ n, (D n).num = (D 0).num) (hd : ∀ n, (D n).den = (D 0).den) :
    AffineFamily (fun n => raw (D n)) := by
  rintro n (w|j|⟨l,b,c,d⟩)
  · simp [raw]
  · exact ⟨rfl, by simp [raw,latent], by simp [raw,latent],ht n j⟩
  · have eq (n : ℕ) : command (D n) l b c d = command (D 0) l b c d := by
      cases c <;> cases d <;> simp [command, hn n, hd n]
    simp [raw,eq n,eq 1]

variable [Fintype I] [Fintype W]

private def numVal (f : Bool → Vec (Slots I) W ℚ) (l : Slots I) (b : Bool) :=
  if b then (f b).a l else -(f b).a l

private def denVal (f : Bool → Vec (Slots I) W ℚ) (l : Slots I) (b : Bool) :=
  if b then -(f b).t l else (f b).t l

private theorem dot_sub (f : Vec (Slots I) W ℚ) (x y : Vec (Slots I) W ℤ) :
    dot f (diff x y) = dot f x - dot f y := by
  simp [dot,diff,mul_sub,Finset.sum_sub_distrib]
  ring

private theorem dot_latent (f : Vec (Slots I) W ℚ) (x : W → ℤ) :
    dot f (latent _ x) = eval f.w x := by simp [dot,latent,eval]

private theorem dot_num (f : Bool → Vec (Slots I) W ℚ) (l : Slots I) (b : Bool) :
    dot (f b) (numAx l b) = numVal f l b := by
  cases b <;> simp [dot,numAx,numVal,basis,mul_ite]

private theorem dot_den (f : Bool → Vec (Slots I) W ℚ) (l : Slots I) (b : Bool) :
    dot (f b) (denAx l b) = denVal f l b := by
  cases b <;> simp [dot,denAx,denVal,basis,mul_ite]

private theorem signed_iff (D : Ratios I W S) (f : Bool → Vec (Slots I) W ℚ) :
    Signs (raw D) f ↔
      (∀ w, 0 < (f false).w w) ∧ (∀ j, 0 < eval (f true).w (D.test j)) ∧
        ∀ l b, Side (pos l b) (eval (f b).w (D.num l.1 b)) (eval (f b).w (D.den l.1 b))
          (numVal f l b) (denVal f l b) := by
  have rule (l : Slots I) (b : Bool) :
      (∀ c d, 0 < dot (f b) (command D l b c d)) ↔
      Side (pos l b) (eval (f b).w (D.num l.1 b)) (eval (f b).w (D.den l.1 b))
        (numVal f l b) (denVal f l b) := by
    cases eq : pos l b <;>
      simp [Bool.forall_bool,command,eq,dot_sub,dot_num,dot_den,dot_latent,Side,sub_pos,and_assoc]
  simp only [Signs,Labels,Sum.forall,Prod.forall,raw,Sum.elim_inl,Sum.elim_inr,dot_latent,eval_basis]
  exact and_congr_right fun _ => and_congr_right fun _ => by
    simp only [Slots,rule]

theorem raw_good (D : Ratios I W S) : Good (extend (raw D)) := by
  apply extend_good
  · intro f h w
    exact (eval_basis f w).symm.trans (h (.inl w))
  · intro f h l
    have a := (signed_iff D f).mp h
    exact ⟨neg_pos.mp (a.2.2 l false).1,(a.2.2 l false).2.1,
      (a.2.2 l true).1,neg_pos.mp (a.2.2 l true).2.1⟩

theorem raw_solves (D : Ratios I W S) : Solvable (raw D) ↔ possible D := by
  constructor
  · rintro ⟨f,h,w⟩
    obtain ⟨hf,hg,hc⟩ := (signed_iff D f).mp h
    refine ⟨(f false).w,(f true).w,hf,hg,fun i => same_of_slots ?_⟩
    intro p
    exact ⟨_,_,_,_,hc (i,p) false,hc (i,p) true,w (i,p)⟩
  · rintro ⟨f,g,hf,hg,hw⟩
    have spec (l : Slots I) := slots_of_same (hw l.1) l.2
    choose x y z w h using spec
    let F : Bool → Vec (Slots I) W ℚ
      | false => ⟨-x,y,f⟩
      | true => ⟨z,-w,g⟩
    refine ⟨F,(signed_iff D F).mpr ⟨hf,hg,?_⟩,?_⟩
    · intro l b
      cases b
      · simpa [F,numVal,denVal,pos] using (h l).1
      · simpa [F,numVal,denVal,pos] using (h l).2.1
    · intro l
      simpa [Same,F] using (h l).2.2

end
end QPacket.Encoding
