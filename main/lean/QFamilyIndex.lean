import QAmbient
import QFullChart
import Mathlib.Data.Fintype.OfMap

/-! A parameter-independent finite index for the points in the compressed lattice. -/
namespace QGrid.Indexing
open QChart QPacket QCube

variable {L W C J : Type} [DecidableEq L] [Fintype C]

structure Entry (L C J : Type) [DecidableEq L] [Fintype C] where
  layer : Mode L C J
  bits : Cube C
  moved : Bool
  time : L → ℤ
  chart : Chart layer bits moved
  listed : Listed layer bits moved time

theorem same {u v : Entry L C J} (m : u.layer = v.layer) (b : u.bits = v.bits)
    (r : u.moved = v.moved) (t : u.time = v.time) : u = v := by
  cases u
  cases v
  simp_all

theorem short (u : Entry L C J) (i : L) : |u.time i| ≤ 2 := by
  rcases u.listed with ⟨_,_,e|h⟩|⟨_,e⟩
  · simp [e]
  · unfold Thick at h
    split at h
    · rename_i l _
      obtain ⟨_,z,hz,e⟩ := h
      by_cases he : i = l
      · simpa [e,he] using hz
      · simp [e,he]
    · contradiction
  · simp [e]

def code (u : Entry L C J) : Mode L C J × Cube C × Bool × (L → Fin 5) :=
  (u.layer,u.bits,u.moved,fun i =>
    ⟨(u.time i + 2).toNat, by have h := abs_le.mp (short u i); omega⟩)

theorem code_inj : Function.Injective (code (L := L) (C := C) (J := J)) := by
  intro u v e
  obtain ⟨m,b,r,t⟩ := (show u.layer = v.layer ∧ u.bits = v.bits ∧ u.moved = v.moved ∧
      (code u).2.2.2 = (code v).2.2.2 by simpa only [code,Prod.mk.injEq] using e)
  apply same m b r
  funext i
  have h : (u.time i + 2).toNat = (v.time i + 2).toNat :=
    congrArg Fin.val (congrFun t i)
  have h₁ := abs_le.mp (short u i)
  have h₂ := abs_le.mp (short v i)
  omega

variable [DecidableEq C] [DecidableEq J]

def item (D : Tests L W J) (l : L) (u : Entry L C J) : Dim l W C J → ℤ :=
  dropAt l (point D u.layer u.bits u.moved) (times D u.layer u.moved u.time)

theorem all_points (D : Tests L W J) (l : L) :
    Set.range (item D l (C := C)) = Reduced D l C := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,_,⟨u.layer,u.bits,u.moved,u.time,u.chart,u.listed,rfl,rfl⟩,rfl⟩
  · rintro ⟨z,t,⟨m,b,r,s,h,g,rfl,rfl⟩,rfl⟩
    exact ⟨⟨m,b,r,s,h,g⟩,rfl⟩

variable [Fintype L] [Fintype J]

theorem recover_one (l : L) (z z' : Ground L W C J) (t t' : L → ℤ)
    (hz : World z) (hz' : World z') (e : dropAt l z t = dropAt l z' t') :
    z = z' ∧ t = t' := by
  classical
  have other (x : Ix L W C J) (h : x ≠ sel (.inl l)) : z x = z' x :=
    congrFun e (.inl ⟨x,h⟩)
  refine ⟨?_,funext (fun i => congrFun e (.inr i))⟩
  funext x
  by_cases h : x = sel (.inl l)
  · subst x
    let m : Mode L C J := .inl l
    have rest : (∑ i ∈ Finset.univ.erase m, z (sel i)) =
        ∑ i ∈ Finset.univ.erase m, z' (sel i) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply other
      intro h'
      exact (Finset.mem_erase.mp hi).1 (Sum.inl.inj h')
    unfold World at hz hz'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), rest] at hz
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hz'
    exact add_right_cancel (hz.trans hz'.symm)
  · exact other x h

theorem distinct [Fintype W] (D : Tests L W J) (good : Good D) (l : L) :
    Function.Injective (item D l (C := C)) := by
  rintro ⟨m,b,r,t,h,u⟩ ⟨m',b',r',t',h',u'⟩ e
  obtain ⟨p,q⟩ := recover_one l _ _ _ _ (world_point D m b r) (world_point D m' b' r') e
  obtain ⟨rfl,rfl,rfl⟩ := Recover.unique D good h h' p
  have he : t = t' := funext (fun i => add_right_cancel (congrFun q i))
  subst t'
  rfl

end QGrid.Indexing
