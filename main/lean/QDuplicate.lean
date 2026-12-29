import QAmbient

/-! Repeat a constant signed test without adding a moving index. -/
namespace QPacket

variable {L W J : Type}

private def copyIndex (j : J) (r : ℕ) : J ⊕ Fin r → J :=
  Sum.elim id (fun _ => j)

private def repeatTest (D : Tests L W J) (j : J) (r : ℕ) :
    Tests L W (J ⊕ Fin r) :=
  ⟨D.kind ∘ copyIndex j r, D.shift ∘ copyIndex j r⟩

private theorem repeat_motion (D : ℕ → Tests L W J) (mv : Moves D)
    (j : J) (h : ∀ n, (D n).shift j = (D 0).shift j) (r : ℕ) :
    Moves (fun n => repeatTest (D n) j r) := by
  classical
  obtain ⟨a,b,o,hne,hm⟩ := mv
  refine ⟨.inl a,.inl b,o,by simpa using hne,?_⟩
  rintro n (i|i)
  · obtain ⟨u,v,x,y⟩ := hm n i
    refine ⟨u,v,x,fun w => ?_⟩
    simpa [repeatTest,copyIndex,Q21.step] using y w
  · refine ⟨(hm n j).1,congrArg Vec.a (h n),congrArg Vec.t (h n),?_⟩
    intro w
    simp [repeatTest,copyIndex,Q21.step,h n]

variable [Fintype L] [Fintype W]

private theorem repeat_signs (D : Tests L W J) (j : J) (r : ℕ) (f : Bool → Vec L W ℚ) :
    Signs (repeatTest D j r) f ↔ Signs D f :=
  ⟨fun h i => h (.inl i),fun h i => h (copyIndex j r i)⟩

private theorem repeat_good (D : Tests L W J) (good : Good D) (j : J) (r : ℕ) :
    Good (repeatTest D j r) := by
  obtain ⟨⟨a,b,ha,hb,op⟩,unit,span,pos⟩ := good
  exact ⟨⟨.inl a,.inl b,ha,hb,op⟩,fun i => unit (copyIndex j r i),
    fun f h => span f (fun k => h (.inl k)),
    fun f h => pos f ((repeat_signs D j r f).mp h)⟩

theorem duplicate (D : ℕ → Tests L W J) (good : ∀ n, Good (D n)) (mv : Moves D)
    (fixed : ∃ j, ∀ n, (D n).shift j = (D 0).shift j) (r : ℕ) :
    ∃ D' : ℕ → Tests L W (J ⊕ Fin r), Moves D' ∧ (∀ n, Good (D' n)) ∧
      ∀ n, Solvable (D' n) ↔ Solvable (D n) := by
  obtain ⟨j,h⟩ := fixed
  refine ⟨fun n => repeatTest (D n) j r,repeat_motion D mv j h r,
    fun n => repeat_good (D n) (good n) j r,fun n => ?_⟩
  simp only [Solvable,Works,repeat_signs]

end QPacket
