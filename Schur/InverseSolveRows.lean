module
public import Schur.InverseSolveOuterControl
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

structure SolveRowsReady (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ)
    (j : Fin width) (remaining : ℕ) : Prop where
  context : SolveContext s b width rbase ubase xbase
  pc : s.pc=7
  remaining : s.naturals 37=remaining
  column : s.naturals 36=j.val

inductive SolveRowsTrace (b width rbase ubase xbase : ℕ) (j : Fin width) :
    MachineState solveProgram→MachineState solveProgram→ℕ→Prop
  | zero (s : MachineState solveProgram) : SolveRowsTrace b width rbase ubase xbase j s s 0
  | step {s mid out : MachineState solveProgram} (i : Fin width)
      (row : SolveRowSuccess s mid b width rbase ubase xbase i j)
      (rest : SolveRowsTrace b width rbase ubase xbase j mid out i.val) :
      SolveRowsTrace b width rbase ubase xbase j s out (i.val+1)
  | failure {s out : MachineState solveProgram} (i : Fin width)
      (guard : qrRoundedAbsSq b (memoryComplex s.memory rbase width i.val i.val)=0)
      (row : SolveRowFailure s out b) :
      SolveRowsTrace b width rbase ubase xbase j s out (i.val+1)

structure SolveStopped (initial current : MachineState solveProgram) (b : ℕ) : Prop where
  status : current.status=.running
  precision : current.precision=some b
  pc : current.pc=300
  flag : current.naturals 47=1
  bits : current.usedBits=initial.usedBits

theorem solve_rows_trace_return {b width rbase ubase xbase : ℕ} {j : Fin width}
    {s out : MachineState solveProgram} {remaining : ℕ}
    (trace : SolveRowsTrace b width rbase ubase xbase j s out remaining)
    (ready : SolveRowsReady s b width rbase ubase xbase j remaining) :
    (SolveRowsReady out b width rbase ubase xbase j 0 ∧ out.usedBits=s.usedBits) ∨
      SolveStopped s out b := by
  induction trace with
  | zero s => exact Or.inl ⟨ready,rfl⟩
  | step i row rest ih =>
    have next : SolveRowsReady _ b width rbase ubase xbase j i.val :=
      ⟨row.context,row.pc,row.remaining,row.column⟩
    rcases ih next with normal | failed
    · exact Or.inl ⟨normal.1,normal.2.trans row.bits⟩
    · exact Or.inr ⟨failed.status,failed.precision,failed.pc,failed.flag,failed.bits.trans row.bits⟩
  | failure i guard row =>
    exact Or.inr ⟨row.status,row.precision,row.pc,row.flag,row.bits⟩

theorem solve_rows_trace_memory {b width rbase ubase xbase : ℕ} {j : Fin width}
    {s out : MachineState solveProgram} {remaining : ℕ}
    (trace : SolveRowsTrace b width rbase ubase xbase j s out remaining)
    (a : ℕ) (ha : ∀ i : Fin width,a≠address xbase width i.val j.val ∧
      a≠address xbase width i.val j.val+1) : out.memory a=s.memory a := by
  induction trace with
  | zero => rfl
  | step i row rest ih => exact ih.trans (row.memory a (ha i).1 (ha i).2)
  | failure i guard row => exact congrFun row.memory a

theorem solve_rows_execution {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ) (j : Fin width)
    (remaining : ℕ) (hbound : remaining≤width)
    (ready : SolveRowsReady s b width rbase ubase xbase j remaining) :
    ∃ steps≤(24*width+44)*remaining,
      SolveRowsTrace b width rbase ubase xbase j s (runFrom solveProgram A tape s steps) remaining := by
  induction remaining generalizing s with
  | zero => exact ⟨0,by omega,SolveRowsTrace.zero s⟩
  | succ remaining ih =>
    let i : Fin width := ⟨remaining,by omega⟩
    obtain ⟨first,hfirst,row⟩ := solve_row_step A tape s b width rbase ubase xbase i j
      ready.context ready.pc ready.remaining ready.column
    let mid := runFrom solveProgram A tape s first
    by_cases hd : qrRoundedAbsSq b (memoryComplex s.memory rbase width i.val i.val)=0
    · have failed : SolveRowFailure s mid b := by simpa only [SolveRowOutcome,hd,ite_true] using row
      have hb : first≤(24*width+44)*(remaining+1) := by
        have hsub : width-(i.val+1)≤width := Nat.sub_le _ _
        have hnonneg : 0≤(24*width+44)*remaining := Nat.zero_le _
        rw [Nat.mul_succ]
        omega
      exact ⟨first,hb,SolveRowsTrace.failure i hd failed⟩
    · have normal : SolveRowSuccess s mid b width rbase ubase xbase i j := by
        simpa only [SolveRowOutcome,ite_eq_right hd] using row
      have next : SolveRowsReady mid b width rbase ubase xbase j remaining :=
        ⟨normal.context,normal.pc,normal.remaining,normal.column⟩
      obtain ⟨rest,hrest,trace⟩ := ih mid (by omega) next
      refine ⟨first+rest,?_,?_⟩
      · have hsub : width-(i.val+1)≤width := Nat.sub_le _ _
        rw [Nat.mul_succ]
        omega
      · rw [Operational.runFrom_add]
        exact SolveRowsTrace.step i normal trace

end SchurFormal.InverseSolveVM
