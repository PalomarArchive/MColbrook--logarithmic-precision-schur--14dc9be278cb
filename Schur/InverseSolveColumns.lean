module
public import Schur.InverseSolveColumn
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

theorem solve_column_other_output {s t : MachineState solveProgram}
    {b width rbase ubase xbase : ℕ} {j : Fin width}
    (column : SolveColumnSuccess s t b width rbase ubase xbase j)
    (k l : Fin width) (hne : l≠j) :
    memoryComplex t.memory xbase width k.val l.val=memoryComplex s.memory xbase width k.val l.val := by
  have sep (e f : ℕ) (he : e<2) (hf : f<2) (i : Fin width)
      (eq : address xbase width k.val l.val+e=address xbase width i.val j.val+f) : False := by
    have hj:=address_component_injective l.isLt j.isLt he hf eq
    exact hne (Fin.ext hj.2.1)
  have h0 := column.memory (address xbase width k.val l.val) (fun i=>
    ⟨by intro h;exact sep 0 0 (by omega) (by omega) i (by simpa using h),
      by intro h;exact sep 0 1 (by omega) (by omega) i (by simpa using h)⟩)
  have h1 := column.memory (address xbase width k.val l.val+1) (fun i=>
    ⟨by intro h;exact sep 1 0 (by omega) (by omega) i (by simpa using h),
      by intro h;exact sep 1 1 (by omega) (by omega) i h⟩)
  simp only [memoryComplex,h0,h1]

structure SolveMatrixValues (initial current : MachineState solveProgram)
    (b width rbase ubase xbase completed : ℕ) : Prop where
  rValues : ∀ k l : Fin width,memoryComplex current.memory rbase width k.val l.val=
    memoryComplex initial.memory rbase width k.val l.val
  uValues : ∀ k l : Fin width,memoryComplex current.memory ubase width k.val l.val=
    memoryComplex initial.memory ubase width k.val l.val
  solved : ∀ l : Fin width,l.val<completed → ∀ k : Fin width,
    memoryComplex current.memory xbase width k.val l.val=
    inverseTriangularMatrix b width
      (fun k l=>memoryComplex initial.memory rbase width k.val l.val)
      (fun k l=>memoryComplex initial.memory ubase width k.val l.val) k l
  outside : ∀ a,a<xbase ∨ xbase+2*width*width≤a → current.memory a=initial.memory a

theorem solve_matrix_values_step {initial s t : MachineState solveProgram}
    {b width rbase ubase xbase : ℕ} {j : Fin width}
    (column : SolveColumnSuccess s t b width rbase ubase xbase j)
    (values : SolveMatrixValues initial s b width rbase ubase xbase j.val) :
    SolveMatrixValues initial t b width rbase ubase xbase (j.val+1) := by
  have rEq : (fun k l : Fin width=>memoryComplex s.memory rbase width k.val l.val)=
      (fun k l : Fin width=>memoryComplex initial.memory rbase width k.val l.val) :=
    funext (fun k=>funext (values.rValues k))
  have uEq : (fun k l : Fin width=>memoryComplex s.memory ubase width k.val l.val)=
      (fun k l : Fin width=>memoryComplex initial.memory ubase width k.val l.val) :=
    funext (fun k=>funext (values.uValues k))
  refine ⟨fun k l=>(column.rValues k l).trans (values.rValues k l),
    fun k l=>(column.uValues k l).trans (values.uValues k l),?_,?_⟩
  · intro l hl k
    by_cases hj : l=j
    · subst l
      rw [column.values,rEq,uEq]
    · rw [solve_column_other_output column k l hj]
      exact values.solved l (by have hne : l.val≠j.val :=fun h=>hj (Fin.ext h);omega) k
  · intro a ha
    have outside : ∀ k : Fin width,a≠address xbase width k.val j.val ∧
        a≠address xbase width k.val j.val+1 := by
      intro k
      have bounds:=address_bounds (base:=xbase) k.isLt j.isLt
      rcases ha with ha | ha <;>constructor <;>omega
    exact (column.memory a outside).trans (values.outside a ha)

theorem solve_columns_execution {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (initial s : MachineState solveProgram) (b width rbase ubase xbase completed remaining : ℕ)
    (context : SolveContext s b width rbase ubase xbase) (hpc : s.pc=5)
    (hj : s.naturals 36=completed) (hbound : completed+remaining≤width)
    (values : SolveMatrixValues initial s b width rbase ubase xbase completed)
    (hr : rbase+2*width*width≤xbase) (hu : ubase+2*width*width≤xbase)
    (hdiag : ∀ i : Fin width,qrRoundedAbsSq b (memoryComplex initial.memory rbase width i.val i.val)≠0) :
    ∃ steps≤((24*width+44)*width+4)*remaining,
      let out:=runFrom solveProgram A tape s steps
      SolveContext out b width rbase ubase xbase ∧ out.pc=5 ∧
        out.naturals 36=completed+remaining ∧ out.usedBits=s.usedBits ∧
        SolveMatrixValues initial out b width rbase ubase xbase (completed+remaining) := by
  induction remaining generalizing s completed with
  | zero =>
    refine ⟨0,by omega,context,hpc,?_,rfl,?_⟩
    · simpa only [Nat.add_zero,runFrom] using hj
    · simpa only [Nat.add_zero,runFrom] using values
  | succ remaining ih =>
    let j : Fin width:=⟨completed,by omega⟩
    have diag : ∀ i : Fin width,qrRoundedAbsSq b (memoryComplex s.memory rbase width i.val i.val)≠0 := by
      intro i
      rw [values.rValues]
      exact hdiag i
    obtain ⟨first,hfirst,column⟩:=solve_column_step A tape s b width rbase ubase xbase j context hpc hj hr hu diag
    let mid:=runFrom solveProgram A tape s first
    have next : SolveMatrixValues initial mid b width rbase ubase xbase (completed+1):=
      solve_matrix_values_step column values
    obtain ⟨rest,hrest,ret,pc,counter,bits,result⟩:=ih mid (completed+1) column.context column.pc column.column
      (by omega) next
    refine ⟨first+rest,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [Operational.runFrom_add]
      exact ⟨ret,pc,by simpa only [Nat.add_assoc,Nat.add_comm 1 remaining] using counter,
        bits.trans column.bits,by simpa only [Nat.add_assoc,Nat.add_comm 1 remaining] using result⟩

end SchurFormal.InverseSolveVM
