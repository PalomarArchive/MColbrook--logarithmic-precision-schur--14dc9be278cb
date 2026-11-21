module
public import Schur.InverseSolveValues
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

structure SolveColumnSuccess (initial current : MachineState solveProgram)
    (b width rbase ubase xbase : ℕ) (j : Fin width) : Prop where
  context : SolveContext current b width rbase ubase xbase
  pc : current.pc=5
  column : current.naturals 36=j.val+1
  bits : current.usedBits=initial.usedBits
  rValues : ∀ k l : Fin width,memoryComplex current.memory rbase width k.val l.val=
    memoryComplex initial.memory rbase width k.val l.val
  uValues : ∀ k l : Fin width,memoryComplex current.memory ubase width k.val l.val=
    memoryComplex initial.memory ubase width k.val l.val
  values : ∀ k : Fin width,memoryComplex current.memory xbase width k.val j.val=
    inverseTriangularMatrix b width
      (fun k l=>memoryComplex initial.memory rbase width k.val l.val)
      (fun k l=>memoryComplex initial.memory ubase width k.val l.val) k j
  memory : ∀ a,(∀ k : Fin width,a≠address xbase width k.val j.val ∧
      a≠address xbase width k.val j.val+1) → current.memory a=initial.memory a

theorem solve_column_step {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ) (j : Fin width)
    (context : SolveContext s b width rbase ubase xbase)
    (hpc : s.pc=5) (hj : s.naturals 36=j.val)
    (hr : rbase+2*width*width≤xbase) (hu : ubase+2*width*width≤xbase)
    (hdiag : ∀ i : Fin width,qrRoundedAbsSq b (memoryComplex s.memory rbase width i.val i.val)≠0) :
    ∃ steps≤(24*width+44)*width+4,
      SolveColumnSuccess s (runFrom solveProgram A tape s steps) b width rbase ubase xbase j := by
  let p:=solveColumnStart s
  have ep : runFrom solveProgram A tape s 2=p :=
    solve_column_start_steps A tape s width j.val hpc context.status context.order hj j.isLt context.zero
  have cp:=solve_column_start_context s b width rbase ubase xbase context
  have rp : SolveRowsReady p b width rbase ubase xbase j width :=
    ⟨cp,rfl,by simp [p,solveColumnStart,context.order],by simpa [p,solveColumnStart] using hj⟩
  obtain ⟨count,hcount,trace⟩:=solve_rows_execution A tape p b width rbase ubase xbase j width (by omega) rp
  let q:=runFrom solveProgram A tape p count
  have vp : SolveRowsValues s p b width rbase ubase xbase j width :=
    ⟨fun _ _=>rfl,fun _ _=>rfl,fun k hk=>by have hh:=k.isLt;omega⟩
  obtain ⟨rq,vq,qb⟩:=solve_rows_trace_values trace rp vp hr hu hdiag
  let out:=solveColumnFinish q
  have cq:=solve_column_finish_context q b width rbase ubase xbase rq.context
  have eq : runFrom solveProgram A tape q 2=out :=
    solve_column_finish_steps A tape q rq.pc rq.context.status rq.context.zero rq.remaining rq.context.one
  have eout : runFrom solveProgram A tape s (2+count+2)=out := by
    rw [show 2+count+2=2+(count+2) by omega,Operational.runFrom_add,ep,Operational.runFrom_add]
    exact eq
  refine ⟨2+count+2,by omega,?_⟩
  rw [eout]
  refine ⟨cq,rfl,?_,qb, vq.rValues,vq.uValues,?_,?_⟩
  · simp only [out,solveColumnFinish,Function.update_apply,ite_true]
    exact congrArg (fun k=>k+1) rq.column
  · intro k
    exact vq.solved k (by omega)
  · intro a ha
    exact solve_rows_trace_memory trace a ha

end SchurFormal.InverseSolveVM
