module
public import Schur.InverseSolveInnerLoop
public import Schur.InverseSolveDivisionCall
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 900000

@[expose] def solveRowStart (s : MachineState solveProgram) (width ubase i j : ℕ) :
    MachineState solveProgram :=
  let a := ubase+(i*width+j)*2
  let n0 := Function.update s.naturals 38 i
  let n1 := Function.update n0 39 (i+1)
  let n2 := Function.update n1 46 (i*width)
  let n3 := Function.update n2 46 (i*width+j)
  let n4 := Function.update n3 46 ((i*width+j)*2)
  let n5 := Function.update n4 43 a
  let n6 := Function.update n5 43 (a+1)
  {s with
    pc:=30
    naturals:=n6
    reals:=Function.update (Function.update s.reals 16 (s.memory a)) 17 (s.memory (a+1))}

theorem solve_row_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase i j : ℕ)
    (h : SolveContext s b width rbase ubase xbase)
    (hpc : s.pc=7) (hi : s.naturals 37=i+1) (hj : s.naturals 36=j) :
    runFrom solveProgram A tape s 10=solveRowStart s width ubase i j := by
  apply solve_state_ext
  all_goals simp [runFrom,transition,hpc,h.status,h.precision,h.order,h.uBase,h.zero,h.one,h.two,
    hi,hj,solve_code_7,solve_code_8,solve_code_9,solve_code_10,solve_code_11,solve_code_12,
    solve_code_13,solve_code_14,solve_code_15,solve_code_16,solveRowStart,naturalOperation]

theorem solve_row_start_context (s : MachineState solveProgram) (b width rbase ubase xbase i j : ℕ)
    (h : SolveContext s b width rbase ubase xbase) :
    SolveContext (solveRowStart s width ubase i j) b width rbase ubase xbase := by
  constructor <;> simp [solveRowStart,h.status,h.precision,h.order,h.rBase,h.uBase,h.xBase,
    h.zero,h.one,h.two,h.flag]

theorem solve_row_start_ready (s : MachineState solveProgram) (b width rbase ubase xbase i j : ℕ)
    (h : SolveContext s b width rbase ubase xbase) (hj : s.naturals 36=j) :
    SolveInnerReady (solveRowStart s width ubase i j) b width rbase ubase xbase i j (i+1) :=
  ⟨solve_row_start_context s b width rbase ubase xbase i j h,rfl,
    by simp [solveRowStart],by simp [solveRowStart,hj],by simp [solveRowStart]⟩

theorem solve_row_start_rhs (s : MachineState solveProgram) (width ubase i j : ℕ) :
    solveAccumulator (solveRowStart s width ubase i j)=memoryComplex s.memory ubase width i j := by
  simp [solveAccumulator,solveRowStart,memoryComplex,address,Nat.mul_comm,Nat.add_comm]

@[expose] def solveDivideStart (s : MachineState solveProgram) (width rbase i : ℕ) :
    MachineState solveProgram :=
  let a := rbase+(width*i+i)*2
  let n0 := Function.update s.naturals 46 (width*i)
  let n1 := Function.update n0 46 (width*i+i)
  let n2 := Function.update n1 46 ((width*i+i)*2)
  let n3 := Function.update n2 43 a
  let n4 := Function.update n3 43 (a+1)
  let r0 := Function.update s.reals 0 (s.reals 16)
  let r1 := Function.update r0 1 (s.reals 17)
  let r2 := Function.update r1 2 (s.memory a)
  let r3 := Function.update r2 3 (s.memory (a+1))
  {s with pc:=200,naturals:=n4,reals:=r3}

theorem solve_divide_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase i j : ℕ)
    (h : SolveInnerReady s b width rbase ubase xbase i j width) :
    runFrom solveProgram A tape s 10=solveDivideStart s width rbase i := by
  apply solve_state_ext
  all_goals simp [runFrom,transition,h.pc,h.context.status,h.context.precision,h.context.order,
    h.context.rBase,h.context.one,h.context.two,h.row,h.innerIndex,
    solve_code_30,solve_code_100,solve_code_101,solve_code_102,solve_code_103,solve_code_104,
    solve_code_105,solve_code_106,solve_code_107,solve_code_108,solveDivideStart,naturalOperation]

theorem solve_divide_start_context (s : MachineState solveProgram) (b width rbase ubase xbase i : ℕ)
    (h : SolveContext s b width rbase ubase xbase) :
    SolveContext (solveDivideStart s width rbase i) b width rbase ubase xbase := by
  constructor <;> simp [solveDivideStart,h.status,h.precision,h.order,h.rBase,h.uBase,h.xBase,
    h.zero,h.one,h.two,h.flag]

theorem solve_divide_start_values (s : MachineState solveProgram) (width rbase i : ℕ) :
    (⟨realValue ((solveDivideStart s width rbase i).reals 0),
      realValue ((solveDivideStart s width rbase i).reals 1)⟩ : ℂ)=solveAccumulator s ∧
    (⟨realValue ((solveDivideStart s width rbase i).reals 2),
      realValue ((solveDivideStart s width rbase i).reals 3)⟩ : ℂ)=memoryComplex s.memory rbase width i i := by
  constructor <;> simp [solveDivideStart,solveAccumulator,memoryComplex,address,Nat.mul_comm,Nat.add_comm]

@[expose] def solveStoreFinish (s : MachineState solveProgram) (width xbase i j : ℕ) :
    MachineState solveProgram :=
  let a := xbase+(width*i+j)*2
  let n0 := Function.update s.naturals 46 (width*i)
  let n1 := Function.update n0 46 (width*i+j)
  let n2 := Function.update n1 46 ((width*i+j)*2)
  let n3 := Function.update n2 45 a
  let n4 := Function.update n3 45 (a+1)
  let n5 := Function.update n4 37 i
  {s with
    pc:=7
    naturals:=n5
    memory:=Function.update (Function.update s.memory a (s.reals 13)) (a+1) (s.reals 14)}

theorem solve_store_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase i j : ℕ)
    (h : SolveContext s b width rbase ubase xbase)
    (hpc : s.pc=221) (hf : s.naturals 3=0)
    (hi : s.naturals 38=i) (hj : s.naturals 36=j) :
    runFrom solveProgram A tape s 10=solveStoreFinish s width xbase i j := by
  apply solve_state_ext
  all_goals simp [runFrom,transition,hpc,h.status,h.precision,h.order,h.xBase,h.zero,h.one,h.two,
    hf,hi,hj,solve_code_221,solve_code_222,solve_code_223,solve_code_224,solve_code_225,
    solve_code_226,solve_code_227,solve_code_228,solve_code_229,solve_code_230,
    solveStoreFinish,naturalOperation]

theorem solve_store_finish_context (s : MachineState solveProgram) (b width rbase ubase xbase i j : ℕ)
    (h : SolveContext s b width rbase ubase xbase) :
    SolveContext (solveStoreFinish s width xbase i j) b width rbase ubase xbase := by
  constructor <;> simp [solveStoreFinish,h.status,h.precision,h.order,h.rBase,h.uBase,h.xBase,
    h.zero,h.one,h.two,h.flag]

theorem solve_store_value (s : MachineState solveProgram) (width xbase i j : ℕ) :
    memoryComplex (solveStoreFinish s width xbase i j).memory xbase width i j=
      (⟨realValue (s.reals 13),realValue (s.reals 14)⟩ : ℂ) := by
  apply Complex.ext <;> simp [solveStoreFinish,memoryComplex,address,Nat.mul_comm,Nat.add_comm]

theorem solve_store_memory (s : MachineState solveProgram) (width xbase i j a : ℕ)
    (hr : a≠address xbase width i j) (hi : a≠address xbase width i j+1) :
    (solveStoreFinish s width xbase i j).memory a=s.memory a := by
  simpa [solveStoreFinish,address,Nat.mul_comm,Nat.add_comm] using
    (show (Function.update (Function.update s.memory (address xbase width i j) (s.reals 13))
      (address xbase width i j+1) (s.reals 14)) a=s.memory a by simp [hr,hi])

@[expose] def solveRejected (s : MachineState solveProgram) : MachineState solveProgram :=
  {s with pc:=300,naturals:=Function.update s.naturals 47 1}

theorem solve_reject_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (hpc : s.pc=221) (hs : s.status=.running)
    (hf : s.naturals 3≠0) (h1 : s.naturals 41=1) :
    runFrom solveProgram A tape s 3=solveRejected s := by
  have hn : ¬s.naturals 3<1 := by omega
  apply solve_state_ext
  all_goals simp [runFrom,transition,hpc,hs,h1,hn,solve_code_221,solve_code_222,solve_code_290,solveRejected]

end SchurFormal.InverseSolveVM
