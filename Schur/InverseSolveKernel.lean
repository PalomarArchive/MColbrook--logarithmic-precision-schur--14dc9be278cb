module
public import Schur.InverseSolveColumns
public import Schur.InverseSolveAllPaths
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

structure SolveKernelReturn (initial current : MachineState solveProgram)
    (b width rbase ubase xbase : ℕ) : Prop where
  context : SolveContext current b width rbase ubase xbase
  pc : current.pc=300
  bits : current.usedBits=initial.usedBits
  rValues : ∀ k l : Fin width,memoryComplex current.memory rbase width k.val l.val=
    memoryComplex initial.memory rbase width k.val l.val
  uValues : ∀ k l : Fin width,memoryComplex current.memory ubase width k.val l.val=
    memoryComplex initial.memory ubase width k.val l.val
  values : ∀ k l : Fin width,memoryComplex current.memory xbase width k.val l.val=
    inverseTriangularMatrix b width
      (fun k l=>memoryComplex initial.memory rbase width k.val l.val)
      (fun k l=>memoryComplex initial.memory ubase width k.val l.val) k l
  outside : ∀ a,a<xbase ∨ xbase+2*width*width≤a → current.memory a=initial.memory a

theorem solve_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 32=width) (hr : s.naturals 33=rbase)
    (hu : s.naturals 34=ubase) (hx : s.naturals 35=xbase)
    (hR : rbase+2*width*width≤xbase) (hU : ubase+2*width*width≤xbase)
    (hdiag : ∀ i : Fin width,qrRoundedAbsSq b (memoryComplex s.memory rbase width i.val i.val)≠0) :
    ∃ steps≤((24*width+44)*width+4)*width+6,
      SolveKernelReturn s (runFrom solveProgram A tape s steps) b width rbase ubase xbase := by
  let p:=solveInitialize s
  have ep : runFrom solveProgram A tape s 5=p:=solve_initialize_steps A tape s hpc hs
  have cp:=solve_initialize_context s b width rbase ubase xbase hs hp hw hr hu hx
  have vp : SolveMatrixValues s p b width rbase ubase xbase 0 :=
    ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ h=>by omega,fun _ _=>rfl⟩
  obtain ⟨count,hcount,normal⟩:=solve_columns_execution A tape s p b width rbase ubase xbase 0 width cp rfl
    (by simp [p,solveInitialize]) (by omega) vp hR hU hdiag
  let q:=runFrom solveProgram A tape p count
  have eq : runFrom solveProgram A tape s (5+count)=q := by rw [Operational.runFrom_add,ep]
  have eout : runFrom solveProgram A tape s (5+count+1)={q with pc:=300} := by
    rw [Operational.runFrom_add,eq]
    exact solve_return_steps A tape q width normal.2.1 normal.1.status normal.1.order
      (by simpa only [Nat.zero_add] using normal.2.2.1)
  refine ⟨5+count+1,by omega,?_⟩
  rw [eout]
  have co : SolveContext {q with pc:=300} b width rbase ubase xbase :=
    ⟨normal.1.status,normal.1.precision,normal.1.order,normal.1.rBase,normal.1.uBase,
      normal.1.xBase,normal.1.zero,normal.1.one,normal.1.two,normal.1.flag⟩
  refine ⟨co,rfl,normal.2.2.2.1,normal.2.2.2.2.rValues,normal.2.2.2.2.uValues,?_,normal.2.2.2.2.outside⟩
  intro k l
  exact normal.2.2.2.2.solved l (by simp only [Nat.zero_add];exact l.isLt) k

theorem solve_steps_bound (width : ℕ) :
    ((24*width+44)*width+4)*width+6≤128*(width+1)^3 := by ring_nf;omega

theorem solve_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (steps : ℕ)
    (hfinish : (runFrom solveProgram A tape s steps).status=.running) :
    ∀ i<steps,(runFrom solveProgram A tape s i).pc≠300 := by
  exact runFrom_prefix_avoids_halt A tape s steps hfinish 300 0
    (solve_control_code 300 (by unfold SolveControl;omega))

end SchurFormal.InverseSolveVM
