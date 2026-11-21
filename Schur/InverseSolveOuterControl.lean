module
public import Schur.InverseSolveRow
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000

@[expose] def solveInitialize (s : MachineState solveProgram) : MachineState solveProgram :=
  let n0 := Function.update s.naturals 40 0
  let n1 := Function.update n0 41 1
  let n2 := Function.update n1 42 2
  let n3 := Function.update n2 47 0
  let n4 := Function.update n3 36 0
  {s with pc:=5,naturals:=n4}

theorem solve_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom solveProgram A tape s 5=solveInitialize s := by
  apply solve_state_ext
  all_goals simp [runFrom,transition,hpc,hs,solve_code_0,solve_code_1,solve_code_2,
    solve_code_3,solve_code_4,solveInitialize,naturalOperation]

theorem solve_initialize_context (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ)
    (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 32=width) (hr : s.naturals 33=rbase)
    (hu : s.naturals 34=ubase) (hx : s.naturals 35=xbase) :
    SolveContext (solveInitialize s) b width rbase ubase xbase := by
  constructor <;> simp [solveInitialize,hs,hp,hw,hr,hu,hx]

@[expose] def solveColumnStart (s : MachineState solveProgram) : MachineState solveProgram :=
  {s with pc:=7,naturals:=Function.update s.naturals 37 (s.naturals 32)}

theorem solve_column_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (width j : ℕ)
    (hpc : s.pc=5) (hs : s.status=.running) (hw : s.naturals 32=width)
    (hj : s.naturals 36=j) (hlt : j<width) (hz : s.naturals 40=0) :
    runFrom solveProgram A tape s 2=solveColumnStart s := by
  apply solve_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hw,hj,hlt,hz,solve_code_5,solve_code_6,
    solveColumnStart,naturalOperation]

theorem solve_column_start_context (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ)
    (h : SolveContext s b width rbase ubase xbase) :
    SolveContext (solveColumnStart s) b width rbase ubase xbase := by
  constructor <;> simp [solveColumnStart,h.status,h.precision,h.order,h.rBase,h.uBase,h.xBase,
    h.zero,h.one,h.two,h.flag]

@[expose] def solveColumnFinish (s : MachineState solveProgram) : MachineState solveProgram :=
  {s with pc:=5,naturals:=Function.update s.naturals 36 (s.naturals 36+1)}

theorem solve_column_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (hpc : s.pc=7) (hs : s.status=.running)
    (hz : s.naturals 40=0) (hrow : s.naturals 37=0) (h1 : s.naturals 41=1) :
    runFrom solveProgram A tape s 2=solveColumnFinish s := by
  apply solve_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hrow,h1,solve_code_7,solve_code_260,
    solveColumnFinish,naturalOperation]

theorem solve_column_finish_context (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ)
    (h : SolveContext s b width rbase ubase xbase) :
    SolveContext (solveColumnFinish s) b width rbase ubase xbase := by
  constructor <;> simp [solveColumnFinish,h.status,h.precision,h.order,h.rBase,h.uBase,h.xBase,
    h.zero,h.one,h.two,h.flag]

theorem solve_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (width : ℕ)
    (hpc : s.pc=5) (hs : s.status=.running)
    (hw : s.naturals 32=width) (hj : s.naturals 36=width) :
    runFrom solveProgram A tape s 1={s with pc:=300} := by
  apply solve_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hw,hj,solve_code_5]

end SchurFormal.InverseSolveVM
