import QGrid

/-! Decoding a chart without identifying shifted and unshifted points. -/
namespace QGrid
open QChart QCube QPacket
variable {L W C J : Type} [DecidableEq L] [DecidableEq C] [DecidableEq J] (D : Tests L W J)

theorem world_point [Fintype L] [Fintype C] [Fintype J]
    (m : Mode L C J) (b : Cube C) (r : Bool) : World (point D m b r) := by
  simp [World,point]

namespace Recover

theorem active (m : Mode L C J) (b : Cube C) (r : Bool) (i : Bit C) :
    point D m b r (address D m i) = Zval (b i) := by
  rcases m with l| (h|j) <;> rcases i with (_|_)|c <;> simp [point,address]

theorem inj {x y : Bool} (h : Zval x = Zval y) : x = y := by
  cases x <;> cases y <;> simp_all [Zval]

theorem unique [Fintype L] [Fintype W] (good : Good D)
    {m m' : Mode L C J} {b b' : Cube C} {r r' : Bool}
    (c : Chart m b r) (c' : Chart m' b' r') (e : point D m b r = point D m' b' r') :
    m = m' ∧ b = b' ∧ r = r' := by
  have key : m' = m := by
    by_contra ne
    have a := congrFun e (sel m)
    simp [point,ne] at a
  subst m'
  refine ⟨rfl,funext (fun i => inj ?_),?_⟩
  · rw [← active D m b r i,← active D m b' r' i,e]
  · rcases m with l|(⟨l,i⟩|j)
    · simp [Chart] at c c'
      exact c.trans c'.symm
    · have a := congrFun e (sw l (.inr i))
      apply inj
      simpa [sw,point] using a
    · obtain ⟨w,h|h⟩ := good.2.1 j <;>
        have a := congrFun e (wt w) <;> apply inj <;> simpa [wt,point,h] using a

end Recover

theorem X_iff [Fintype L] [Fintype C] [Fintype W] (good : Good D)
    (m : Mode L C J) (b : Cube C) (r : Bool) (t : L → ℤ) (hc : Chart m b r) :
    X D (point D m b r) (times D m r t) ↔ Listed m b r t := by
  constructor
  · rintro ⟨m',b',r',t',c',u,e,v⟩
    obtain ⟨rfl,rfl,rfl⟩ := Recover.unique D good hc c' e
    have a : t = t' := by
      funext i
      exact add_right_cancel (congrFun v i)
    rwa [a]
  · exact fun h => ⟨m,b,r,t,hc,h,rfl,rfl⟩

end QGrid
