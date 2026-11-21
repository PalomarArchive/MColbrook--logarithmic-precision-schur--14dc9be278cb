module
public import Schur.InverseSolveRows
public import Schur.MatrixMultiplyStorage
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

theorem solve_row_memory_before {s t : MachineState solveProgram}
    {b width rbase ubase xbase : ℕ} {i j : Fin width}
    (row : SolveRowSuccess s t b width rbase ubase xbase i j)
    (a : ℕ) (ha : a<xbase) : t.memory a=s.memory a := by
  have hx : xbase≤address xbase width i.val j.val := by simp [address]
  exact row.memory a (by omega) (by omega)

theorem solve_row_matrix_before {s t : MachineState solveProgram}
    {b width rbase ubase xbase : ℕ} {i j : Fin width}
    (row : SolveRowSuccess s t b width rbase ubase xbase i j)
    (base : ℕ) (hbase : base+2*width*width≤xbase) (k l : Fin width) :
    memoryComplex t.memory base width k.val l.val=memoryComplex s.memory base width k.val l.val := by
  have bounds:=address_bounds (base:=base) k.isLt l.isLt
  have h0:=solve_row_memory_before row (address base width k.val l.val) (by omega)
  have h1:=solve_row_memory_before row (address base width k.val l.val+1) (by omega)
  simp only [memoryComplex,h0,h1]

theorem solve_row_other_output {s t : MachineState solveProgram}
    {b width rbase ubase xbase : ℕ} {i j : Fin width}
    (row : SolveRowSuccess s t b width rbase ubase xbase i j)
    (k l : Fin width) (hne : (k.val,l.val)≠(i.val,j.val)) :
    memoryComplex t.memory xbase width k.val l.val=memoryComplex s.memory xbase width k.val l.val := by
  have sep (e f : ℕ) (he : e<2) (hf : f<2)
      (eq : address xbase width k.val l.val+e=address xbase width i.val j.val+f) : False := by
    have hj:=address_component_injective l.isLt j.isLt he hf eq
    exact hne (by simp [hj.1,hj.2.1])
  have h0 := row.memory (address xbase width k.val l.val)
    (by intro h;exact sep 0 0 (by omega) (by omega) (by simpa using h))
    (by intro h;exact sep 0 1 (by omega) (by omega) (by simpa using h))
  have h1 := row.memory (address xbase width k.val l.val+1)
    (by intro h;exact sep 1 0 (by omega) (by omega) (by simpa using h))
    (by intro h;exact sep 1 1 (by omega) (by omega) h)
  simp only [memoryComplex,h0,h1]

structure SolveRowsValues (initial current : MachineState solveProgram)
    (b width rbase ubase xbase : ℕ) (j : Fin width) (remaining : ℕ) : Prop where
  rValues : ∀ k l : Fin width,memoryComplex current.memory rbase width k.val l.val=
    memoryComplex initial.memory rbase width k.val l.val
  uValues : ∀ k l : Fin width,memoryComplex current.memory ubase width k.val l.val=
    memoryComplex initial.memory ubase width k.val l.val
  solved : ∀ k : Fin width,remaining≤k.val → memoryComplex current.memory xbase width k.val j.val=
    triangularSolve b width (fun k l=>memoryComplex initial.memory rbase width k.val l.val)
      (fun k=>memoryComplex initial.memory ubase width k.val j.val) k

theorem solve_rows_values_step {initial s t : MachineState solveProgram}
    {b width rbase ubase xbase : ℕ} {i j : Fin width}
    (row : SolveRowSuccess s t b width rbase ubase xbase i j)
    (values : SolveRowsValues initial s b width rbase ubase xbase j (i.val+1))
    (hr : rbase+2*width*width≤xbase) (hu : ubase+2*width*width≤xbase) :
    SolveRowsValues initial t b width rbase ubase xbase j i.val := by
  refine ⟨fun k l=>(solve_row_matrix_before row rbase hr k l).trans (values.rValues k l),
    fun k l=>(solve_row_matrix_before row ubase hu k l).trans (values.uValues k l),?_⟩
  intro k hk
  by_cases hki : k=i
  · subst k
    rw [row.value,values.rValues,values.uValues,triangularSolve_row]
    congr 1
    unfold solveRowPairs
    apply congrArg List.ofFn
    funext a
    have ht : i.val+1≤(trailingIndex i a).val := by simp only [trailingIndex];omega
    exact Prod.ext (values.rValues i (trailingIndex i a)) (values.solved (trailingIndex i a) ht)
  · rw [solve_row_other_output row k j (by intro h;apply hki;apply Fin.ext;exact (Prod.mk.inj h).1)]
    exact values.solved k (by have hne : k.val≠i.val := fun h=>hki (Fin.ext h);omega)

theorem solve_rows_trace_values {initial s out : MachineState solveProgram}
    {b width rbase ubase xbase : ℕ} {j : Fin width} {remaining : ℕ}
    (trace : SolveRowsTrace b width rbase ubase xbase j s out remaining)
    (ready : SolveRowsReady s b width rbase ubase xbase j remaining)
    (values : SolveRowsValues initial s b width rbase ubase xbase j remaining)
    (hr : rbase+2*width*width≤xbase) (hu : ubase+2*width*width≤xbase)
    (hdiag : ∀ i : Fin width,qrRoundedAbsSq b (memoryComplex initial.memory rbase width i.val i.val)≠0) :
    SolveRowsReady out b width rbase ubase xbase j 0 ∧
      SolveRowsValues initial out b width rbase ubase xbase j 0 ∧ out.usedBits=s.usedBits := by
  induction trace with
  | zero => exact ⟨ready,values,rfl⟩
  | step i row rest ih =>
    have next : SolveRowsReady _ b width rbase ubase xbase j i.val :=
      ⟨row.context,row.pc,row.remaining,row.column⟩
    have nv:=solve_rows_values_step row values hr hu
    obtain ⟨ret,result,bits⟩:=ih next nv
    exact ⟨ret,result,bits.trans row.bits⟩
  | failure i guard row =>
    have impossible:=hdiag i
    rw [←values.rValues i i] at impossible
    exact (impossible guard).elim

end SchurFormal.InverseSolveVM
