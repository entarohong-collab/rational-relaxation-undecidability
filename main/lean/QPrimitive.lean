import QReindex
import Hilbert10.Internal.ForMathlib.PrimrecInt

/-! The input table in the reduction is primitive recursive for the actual
Primcodable instance of a pair of nested finite function types. -/
namespace Q21
open Primrec

theorem add_int : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have sum := Primrec.nat_add.comp (int_toNat.comp Primrec.fst) (int_toNat.comp Primrec.snd)
  have sub := Primrec.nat_add.comp (int_toNat.comp (int_neg.comp Primrec.fst))
    (int_toNat.comp (int_neg.comp Primrec.snd))
  exact (int_subNat.comp sum sub).of_eq (by rintro ⟨a,b⟩; simp; omega)

theorem list_primitive {N d : ℕ} {x : ℕ → Fin N → Fin d → ℤ} (h : Opposite x) :
    Primrec x := by
  classical
  obtain ⟨a,b,o,_,hx⟩ := h
  apply Primrec.fin_curry.mpr
  apply Primrec.fin_curry.mpr
  let u := (ℕ × Fin N) × Fin d
  have first : Primrec (fun i : u => i.1.1) := Primrec.fst.comp Primrec.fst
  have second : Primrec (fun i : u => i.1.2) := Primrec.snd.comp Primrec.fst
  have third : Primrec (fun i : u => i.2) := Primrec.snd
  have fixed : Primrec (fun i : u => x 0 i.1.2 i.2) :=
    Primrec.fin_app.comp (Primrec.fin_app.comp (Primrec.const (x 0)) second) third
  have rise := Primrec.int_natCast.comp first
  have move : Primrec (fun i : u => step a b i.1.1 i.1.2) :=
    Primrec.ite (Primrec.eq.comp second (Primrec.const a)) (int_neg.comp rise)
      (Primrec.ite (Primrec.eq.comp second (Primrec.const b)) rise (Primrec.const 0))
  have diff := Primrec.ite (Primrec.eq.comp third (Primrec.const o)) move (Primrec.const 0)
  apply (add_int.comp fixed diff).of_eq
  rintro ⟨⟨n,i⟩,j⟩
  change x 0 i j + (if j = o then step a b n i else 0) = x n i j
  rw [hx n i j]
  by_cases eq : j = o <;> by_cases hi : i = a <;> by_cases hj : i = b <;>
    simp [step,eq,hi,hj]

end Q21

