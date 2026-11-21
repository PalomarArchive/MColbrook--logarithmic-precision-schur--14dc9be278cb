module
public import Schur.InverseSolveAllPaths
public import Schur.InverseSolveValues
public import Schur.InverseSolveKernel
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

@[expose] def SolveOutside (width xbase : ℕ) (s t : MachineState solveProgram) : Prop:=
  ∀a,a<xbase ∨ xbase+2*width*width≤a → t.memory a=s.memory a

theorem solve_rows_trace_outside {b width rbase ubase xbase : ℕ} {j : Fin width}
    {s out : MachineState solveProgram} {remaining : ℕ}
    (trace : SolveRowsTrace b width rbase ubase xbase j s out remaining) :
    SolveOutside width xbase s out := by
  intro a ha
  apply solve_rows_trace_memory trace a
  intro i
  have bounds:=address_bounds (base:=xbase) i.isLt j.isLt
  rcases ha with ha | ha <;>constructor <;>omega

theorem solve_columns_all_paths_framed {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase completed remaining : ℕ)
    (context : SolveContext s b width rbase ubase xbase) (hpc : s.pc=5)
    (hj : s.naturals 36=completed) (hbound : completed+remaining≤width) :
    ∃steps≤((24*width+44)*width+4)*remaining,
      let out:=runFrom solveProgram A tape s steps
      ((SolveContext out b width rbase ubase xbase ∧ out.pc=5 ∧
        out.naturals 36=completed+remaining ∧ out.usedBits=s.usedBits) ∨ SolveStopped s out b) ∧
        SolveOutside width xbase s out := by
  induction remaining generalizing s completed with
  | zero =>
    refine ⟨0,by omega,Or.inl ⟨context,hpc,?_,rfl⟩,fun _ _=>rfl⟩
    simpa only [Nat.add_zero,runFrom] using hj
  | succ remaining ih =>
    let j : Fin width:=⟨completed,by omega⟩
    let p:=solveColumnStart s
    have ep : runFrom solveProgram A tape s 2=p:=solve_column_start_steps A tape s width completed
      hpc context.status context.order hj (by omega) context.zero
    have cp:=solve_column_start_context s b width rbase ubase xbase context
    have rp : SolveRowsReady p b width rbase ubase xbase j width:=
      ⟨cp,rfl,by simp [p,solveColumnStart,context.order],by simpa [p,solveColumnStart] using hj⟩
    obtain ⟨first,hfirst,trace⟩:=solve_rows_execution A tape p b width rbase ubase xbase j width (by omega) rp
    let q:=runFrom solveProgram A tape p first
    have eq : runFrom solveProgram A tape s (2+first)=q:=by rw [Operational.runFrom_add,ep]
    have outside : SolveOutside width xbase s q:=by
      intro a ha
      exact solve_rows_trace_outside trace a ha
    rcases solve_rows_trace_return trace rp with normal | failed
    · let mid:=solveColumnFinish q
      have cm:=solve_column_finish_context q b width rbase ubase xbase normal.1.context
      have em : runFrom solveProgram A tape s (2+first+2)=mid:=by
        rw [Operational.runFrom_add,eq]
        exact solve_column_finish_steps A tape q normal.1.pc normal.1.context.status
          normal.1.context.zero normal.1.remaining normal.1.context.one
      have jm : mid.naturals 36=completed+1:=by
        simp only [mid,solveColumnFinish,Function.update_apply,ite_true]
        exact congrArg (fun k=>k+1) normal.1.column
      obtain ⟨rest,hrest,outcome,frame⟩:=ih mid (completed+1) cm rfl jm (by omega)
      refine ⟨(2+first+2)+rest,?_,?_,?_⟩
      · rw [Nat.mul_succ];omega
      · rw [Operational.runFrom_add,em]
        rcases outcome with good | bad
        · exact Or.inl ⟨good.1,good.2.1,by simpa only [Nat.add_assoc,Nat.add_comm 1 remaining] using good.2.2.1,
            good.2.2.2.trans normal.2⟩
        · exact Or.inr ⟨bad.status,bad.precision,bad.pc,bad.flag,bad.bits.trans normal.2⟩
      · rw [Operational.runFrom_add,em]
        intro a ha
        exact (frame a ha).trans (outside a ha)
    · refine ⟨2+first,?_,?_,?_⟩
      · rw [Nat.mul_succ];omega
      · rw [eq]
        exact Or.inr ⟨failed.status,failed.precision,failed.pc,failed.flag,failed.bits⟩
      · rw [eq]
        exact outside

theorem solve_entry_all_paths_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 32=width) (hr : s.naturals 33=rbase)
    (hu : s.naturals 34=ubase) (hx : s.naturals 35=xbase) :
    ∃steps≤128*(width+1)^3,
      let out:=runFrom solveProgram A tape s steps
      out.pc=300 ∧ out.status=.running ∧ out.precision=some b ∧ out.usedBits=s.usedBits ∧
        (out.naturals 47=0 ∨ out.naturals 47=1) ∧ SolveOutside width xbase s out := by
  let p:=solveInitialize s
  have ep : runFrom solveProgram A tape s 5=p:=solve_initialize_steps A tape s hpc hs
  have cp:=solve_initialize_context s b width rbase ubase xbase hs hp hw hr hu hx
  obtain ⟨count,hcount,outcome,frame⟩:=solve_columns_all_paths_framed A tape p b width rbase ubase xbase 0 width cp rfl
    (by simp [p,solveInitialize]) (by omega)
  let q:=runFrom solveProgram A tape p count
  have eq : runFrom solveProgram A tape s (5+count)=q:=by rw [Operational.runFrom_add,ep]
  rcases outcome with normal | failed
  · have eout : runFrom solveProgram A tape s (5+count+1)={q with pc:=300}:=by
      rw [Operational.runFrom_add,eq]
      exact solve_return_steps A tape q width normal.2.1 normal.1.status normal.1.order
        (by simpa only [Nat.zero_add] using normal.2.2.1)
    refine ⟨5+count+1,?_,?_⟩
    · exact (show 5+count+1≤((24*width+44)*width+4)*width+6 by omega).trans (solve_steps_bound width)
    · rw [eout]
      exact ⟨rfl,normal.1.status,normal.1.precision,normal.2.2.2,Or.inl normal.1.flag,frame⟩
  · refine ⟨5+count,?_,?_⟩
    · exact (show 5+count≤((24*width+44)*width+4)*width+6 by omega).trans (solve_steps_bound width)
    · rw [eq]
      exact ⟨failed.pc,failed.status,failed.precision,failed.bits,Or.inr failed.flag,frame⟩

end SchurFormal.InverseSolveVM
