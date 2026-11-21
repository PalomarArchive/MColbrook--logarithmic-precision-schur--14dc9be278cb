module
public import Schur.LocalSplitProjectorCalls
public import Schur.LocalSplitProjectorMemory
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem projector_identity_stage {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (ctx : SplitThresholdContext s b p used) (hb : 2≤b)
    (hpc : s.pc=2899) (hf : s.naturals 108=0) :
    let result:=runFrom splitProgram A tape s (8*p.m*p.m+5*p.m+23)
    SplitCallFrame s result ∧ result.pc=3040 ∧
      result.naturals 3=2*p.m*p.m ∧ result.naturals 4=inverseR p.work p.m ∧
      result.naturals 5=p.work ∧ result.naturals 6=p.work ∧
      memoryMatrix p.m (inverseR p.work p.m) result.memory=1 ∧
      memoryMatrix p.m p.work result.memory=memoryMatrix p.m p.work s.memory ∧
      ∀a,(a<p.work ∨ p.work+4*p.m*p.m≤a) → result.memory a=s.memory a := by
  let u:=projectorFillStart s b
  have eu : runFrom splitProgram A tape s 5=u:=projector_fill_start_steps A tape s b hpc ctx.status ctx.precision hf ctx.zero
  have fu:=(projector_fixed_frames s b ctx.status).1
  have cu:=split_threshold_context_call s u b p used ctx fu
  have fill:=projector_fill_call A tape u b (2*p.m*p.m) (inverseR p.work p.m) rfl cu.status cu.precision
    (by simp [u,projectorFillStart,ctx.entries]) (by simp [u,projectorFillStart,ctx.inverseR])
  let z:=runFrom splitProgram A tape u (4*(2*p.m*p.m)+3)
  have cz:=split_threshold_context_call u z b p used cu fill.1
  let v:=projectorDiagonalStart z b
  have ev : runFrom splitProgram A tape z 6=v:=projector_diagonal_start_steps A tape z b fill.2.1 cz.status cz.precision cz.zero cz.one cz.two
  have fv:=(projector_fixed_frames z b cz.status).2.1
  have cv:=split_threshold_context_call z v b p used cz fv
  have diag:=projector_diagonal_call A tape v b p.m (inverseR p.work p.m) rfl cv.status cv.precision
    (by simp [v,projectorDiagonalStart,cz.order]) (by simp [v,projectorDiagonalStart,cz.inverseR])
    (by simp [v,projectorDiagonalStart,cz.order])
  let d:=runFrom splitProgram A tape v (5*p.m+3)
  have cd:=split_threshold_context_call v d b p used cv diag.1
  let r:=projectorSubtractStart d
  have er : runFrom splitProgram A tape d 6=r:=projector_subtract_start_steps A tape d diag.2.1 cd.status cd.zero
  have fr:=(projector_fixed_frames d b cd.status).2.2.1
  have execution : runFrom splitProgram A tape s (8*p.m*p.m+5*p.m+23)=r:=by
    rw [show 8*p.m*p.m+5*p.m+23=5+((4*(2*p.m*p.m)+3)+(6+((5*p.m+3)+6))) by ring,
      Operational.runFrom_add,eu,Operational.runFrom_add,Operational.runFrom_add,ev,Operational.runFrom_add,er]
  have low : ∀a,a < inverseR p.work p.m → d.memory a=s.memory a:=by
    intro a ha
    rw [diag.2.2 a,ite_eq_right (projector_diagonal_outside p.m (inverseR p.work p.m) a (Or.inl ha))]
    change z.memory a=s.memory a
    rw [fill.2.2 a,ite_eq_right (by omega)]
    rfl
  have identity : memoryMatrix p.m (inverseR p.work p.m) d.memory=1:=by
    apply QRFactorVM.factor_identity_memory p.m (inverseR p.work p.m) v.memory d.memory (v.reals 0)
    · simpa [v,projectorDiagonalStart] using projector_one_value b hb
    · intro a hlo hhi
      change realValue (z.memory a)=0
      rw [fill.2.2 a,ite_eq_left (by simpa only [Nat.mul_assoc] using And.intro hlo hhi)]
      exact projector_zero_value b
    · exact diag.2.2
  have frame:=projector_frame_trans s u r fu
    (projector_frame_trans u z r fill.1 (projector_frame_trans z v r fv (projector_frame_trans v d r diag.1 fr)))
  rw [execution]
  refine ⟨frame,rfl,?_,?_,?_,?_,identity,?_,?_⟩
  · simp [r,projectorSubtractStart,cd.entries]
  · simp [r,projectorSubtractStart,cd.inverseR]
  · simp [r,projectorSubtractStart,cd.y,yBase]
  · simp [r,projectorSubtractStart,cd.y,yBase]
  · exact projector_memory_matrix_before s.memory d.memory p.work (inverseR p.work p.m)
      (by simp [inverseR]) low
  · intro a ha
    change d.memory a=s.memory a
    have outside : a < inverseR p.work p.m ∨ inverseR p.work p.m+2*p.m*p.m≤a:=by
      rcases ha with h|h
      · left;dsimp [inverseR];omega
      · right;dsimp [inverseR];nlinarith
    rw [diag.2.2 a,ite_eq_right (projector_diagonal_outside p.m (inverseR p.work p.m) a outside)]
    change z.memory a=s.memory a
    rw [fill.2.2 a,ite_eq_right (by rcases outside with h|h <;> omega)]
    rfl

end SchurFormal.LocalSplitVM
