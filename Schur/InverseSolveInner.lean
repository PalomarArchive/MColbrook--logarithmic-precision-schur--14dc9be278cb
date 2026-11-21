module
public import Schur.InverseSolveControl
public import Schur.MatrixMultiplyProgram
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

@[expose] def solveInnerLoaded (s : MachineState solveProgram) (width rbase xbase i j k : ℕ) :
    MachineState solveProgram :=
  let ra := rbase+(width*i+k)*2
  let xa := xbase+(width*k+j)*2
  let r0 := Function.update s.reals 0 (s.memory ra)
  let r1 := Function.update r0 1 (s.memory (ra+1))
  let r2 := Function.update r1 2 (s.memory xa)
  let r3 := Function.update r2 3 (s.memory (xa+1))
  let n0 := Function.update s.naturals 46 (width*i)
  let n1 := Function.update n0 46 (width*i+k)
  let n2 := Function.update n1 46 ((width*i+k)*2)
  let n3 := Function.update n2 43 ra
  let n4 := Function.update n3 43 (ra+1)
  let n5 := Function.update n4 46 (width*k)
  let n6 := Function.update n5 46 (width*k+j)
  let n7 := Function.update n6 46 ((width*k+j)*2)
  let n8 := Function.update n7 44 xa
  let n9 := Function.update n8 44 (xa+1)
  {s with pc:=45,reals:=r3,naturals:=n9}

theorem solve_inner_load_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase i j k : ℕ)
    (h : SolveInnerReady s b width rbase ubase xbase i j k) (hk : k<width) :
    runFrom solveProgram A tape s 15=solveInnerLoaded s width rbase xbase i j k := by
  apply solve_state_ext
  all_goals simp [runFrom,transition,h.pc,h.context.status,h.context.precision,h.context.order,
    h.context.rBase,h.context.xBase,h.context.one,h.context.two,h.row,h.column,h.innerIndex,hk,
    solve_code_30,solve_code_31,solve_code_32,solve_code_33,solve_code_34,solve_code_35,
    solve_code_36,solve_code_37,solve_code_38,solve_code_39,solve_code_40,solve_code_41,
    solve_code_42,solve_code_43,solve_code_44,solveInnerLoaded,naturalOperation,Nat.mul_comm]

@[expose] noncomputable def solveInnerArithmetic (s : MachineState solveProgram) (b : ℕ) :
    MachineState solveProgram :=
  let p := roundBits b (realValue (s.reals 0)*realValue (s.reals 2))
  let q := roundBits b (realValue (s.reals 1)*realValue (s.reals 3))
  let r := roundBits b (realValue (s.reals 0)*realValue (s.reals 3))
  let t := roundBits b (realValue (s.reals 1)*realValue (s.reals 2))
  let pr := roundBits b (realValue p-realValue q)
  let pi := roundBits b (realValue r+realValue t)
  let zr := roundBits b (realValue (s.reals 16)-realValue pr)
  let zi := roundBits b (realValue (s.reals 17)-realValue pi)
  let r4 := Function.update s.reals 4 p
  let r5 := Function.update r4 5 q
  let r6 := Function.update r5 6 r
  let r7 := Function.update r6 7 t
  let r8 := Function.update r7 8 pr
  let r9 := Function.update r8 9 pi
  let r16 := Function.update r9 16 zr
  let r17 := Function.update r16 17 zi
  {s with pc:=30,reals:=r17,naturals:=Function.update s.naturals 39 (s.naturals 39+1)}

theorem solve_inner_arithmetic_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState solveProgram) (b : ℕ)
    (hpc : s.pc=45) (hs : s.status=.running) (hp : s.precision=some b)
    (h1 : s.naturals 41=1) :
    runFrom solveProgram A tape s 9=solveInnerArithmetic s b := by
  apply solve_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,h1,solve_code_45,solve_code_46,solve_code_47,
    solve_code_48,solve_code_49,solve_code_50,solve_code_51,solve_code_52,solve_code_53,
    solveInnerArithmetic,realOperation,naturalOperation]

@[expose] noncomputable def solveInnerAfter (s : MachineState solveProgram)
    (b width rbase xbase i j k : ℕ) : MachineState solveProgram :=
  solveInnerArithmetic (solveInnerLoaded s width rbase xbase i j k) b

theorem solve_inner_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase i j k : ℕ)
    (h : SolveInnerReady s b width rbase ubase xbase i j k) (hk : k<width) :
    runFrom solveProgram A tape s 24=solveInnerAfter s b width rbase xbase i j k := by
  rw [show (24 : ℕ)=15+9 by decide,Operational.runFrom_add,
    solve_inner_load_steps A tape s b width rbase ubase xbase i j k h hk]
  exact solve_inner_arithmetic_steps A tape _ b rfl h.context.status h.context.precision
    (by simpa [solveInnerLoaded] using h.context.one)

theorem solve_inner_ready (s : MachineState solveProgram) (b width rbase ubase xbase i j k : ℕ)
    (h : SolveInnerReady s b width rbase ubase xbase i j k) :
    SolveInnerReady (solveInnerAfter s b width rbase xbase i j k) b width rbase ubase xbase i j (k+1) := by
  have ctx : SolveContext (solveInnerAfter s b width rbase xbase i j k) b width rbase ubase xbase := by
    constructor <;> simp [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded,h.context.status,
      h.context.precision,h.context.order,h.context.rBase,h.context.uBase,h.context.xBase,
      h.context.zero,h.context.one,h.context.two,h.context.flag]
  exact ⟨ctx,rfl,by simp [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded,h.row],
    by simp [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded,h.column],
    by simp [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded,h.innerIndex]⟩

theorem solve_inner_value (s : MachineState solveProgram) (b width rbase xbase i j k : ℕ) :
    (⟨realValue ((solveInnerAfter s b width rbase xbase i j k).reals 16),
      realValue ((solveInnerAfter s b width rbase xbase i j k).reals 17)⟩ : ℂ)=
      roundComplex b ((⟨realValue (s.reals 16),realValue (s.reals 17)⟩ : ℂ)-
        roundComplexMul b (memoryComplex s.memory rbase width i k)
          (memoryComplex s.memory xbase width k j)) := by
  apply Complex.ext <;> simp [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded,
    memoryComplex,address,roundComplexMul,roundComplex,sub_eq_add_neg,Nat.mul_comm,Nat.add_comm]

theorem solve_inner_metadata (s : MachineState solveProgram) (b width rbase xbase i j k : ℕ) :
    (solveInnerAfter s b width rbase xbase i j k).memory=s.memory ∧
      (solveInnerAfter s b width rbase xbase i j k).precision=s.precision ∧
      (solveInnerAfter s b width rbase xbase i j k).usedBits=s.usedBits := ⟨rfl,rfl,rfl⟩

theorem solve_inner_natural (s : MachineState solveProgram) (b width rbase xbase i j k : ℕ)
    (r : Fin 48) (h39 : r≠39) (h43 : r≠43) (h44 : r≠44) (h46 : r≠46) :
    (solveInnerAfter s b width rbase xbase i j k).naturals r=s.naturals r := by
  simp [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded,h39,h43,h44,h46]

end SchurFormal.InverseSolveVM
