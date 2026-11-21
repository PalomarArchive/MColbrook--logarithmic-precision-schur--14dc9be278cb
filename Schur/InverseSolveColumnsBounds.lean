module
public import Schur.InverseSolveRowsBounds
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

theorem solve_columns_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase completed remaining M : ℕ)
    (context : SolveContext s b width rbase ubase xbase) (hpc : s.pc=5)
    (hj : s.naturals 36=completed) (hbound : completed+remaining≤width)
    (hM : 2≤M) (hNat : ∀ a,s.naturals a≤M)
    (hR : rbase+2*width*width≤M) (hU : ubase+2*width*width≤M) (hX : xbase+2*width*width≤M) :
    ∃ steps≤((24*width+44)*width+4)*remaining,
      let out:=runFrom solveProgram A tape s steps
      ((SolveContext out b width rbase ubase xbase ∧ out.pc=5 ∧
        out.naturals 36=completed+remaining ∧ out.usedBits=s.usedBits) ∨ SolveStopped s out b) ∧
      (∀ t,t≤steps → ∀ r,(runFrom solveProgram A tape s t).naturals r≤M^(2^24)) ∧
      (∀ r,out.naturals r≤M) := by
  induction remaining generalizing s completed with
  | zero =>
    refine ⟨0,by omega,Or.inl ⟨context,hpc,?_,rfl⟩,?_,hNat⟩
    · simpa only [Nat.add_zero,runFrom] using hj
    · intro t ht r
      have ht0 : t=0:=by omega
      subst t
      exact (hNat r).trans (Nat.le_self_pow (by decide) M)
  | succ remaining ih =>
    have hw : width≤M:=by rw [←context.order];exact hNat 32
    let j : Fin width:=⟨completed,by omega⟩
    let p:=solveColumnStart s
    have ep : runFrom solveProgram A tape s 2=p:=
      solve_column_start_steps A tape s width completed hpc context.status context.order hj (by omega) context.zero
    have cp:=solve_column_start_context s b width rbase ubase xbase context
    have rp : SolveRowsReady p b width rbase ubase xbase j width:=
      ⟨cp,rfl,by simp [p,solveColumnStart,context.order],by simpa [p,solveColumnStart] using hj⟩
    have np : ∀r,p.naturals r≤M:=solve_column_start_naturals s M hNat
    obtain ⟨count,hcount,outcome,rowPre,nq⟩:=solve_rows_natural_bounds A tape p b width rbase ubase xbase width M j
      (by omega) rp hM np hR hU hX
    let q:=runFrom solveProgram A tape p count
    have eq : runFrom solveProgram A tape s (2+count)=q:=by rw [runFrom_add,ep]
    have startPre:=solve_control_prefix_naturals A tape s M hM hNat
    have before:=prefix_naturals_append A tape s p 2 count (M^(2^24)) ep (fun t ht=>startPre t (by omega)) rowPre
    rcases outcome with normal | failed
    · let mid:=solveColumnFinish q
      have cm:=solve_column_finish_context q b width rbase ubase xbase normal.1.context
      have em : runFrom solveProgram A tape s (2+count+2)=mid:=by
        rw [runFrom_add,eq]
        exact solve_column_finish_steps A tape q normal.1.pc normal.1.context.status
          normal.1.context.zero normal.1.remaining normal.1.context.one
      have jm : mid.naturals 36=completed+1:=by
        simp only [mid,solveColumnFinish,Function.update_apply,ite_true]
        exact congrArg (fun k=>k+1) normal.1.column
      have nm : ∀r,mid.naturals r≤M:=solve_column_finish_naturals q width completed M normal.1.column (by omega) hw nq
      have finishPre:=solve_control_prefix_naturals A tape q M hM nq
      have through:=prefix_naturals_append A tape s q (2+count) 2 (M^(2^24)) eq before (fun t ht=>finishPre t (by omega))
      obtain ⟨rest,hrest,result,restPre,nout⟩:=ih mid (completed+1) cm rfl jm (by omega) nm
      refine ⟨(2+count+2)+rest,?_,?_,?_,?_⟩
      · rw [Nat.mul_succ]
        omega
      · rw [runFrom_add,em]
        rcases result with good | bad
        · exact Or.inl ⟨good.1,good.2.1,by simpa only [Nat.add_assoc,Nat.add_comm 1 remaining] using good.2.2.1,
            good.2.2.2.trans normal.2⟩
        · exact Or.inr ⟨bad.status,bad.precision,bad.pc,bad.flag,bad.bits.trans normal.2⟩
      · exact prefix_naturals_append A tape s mid (2+count+2) rest (M^(2^24)) em through restPre
      · rw [runFrom_add,em]
        exact nout
    · refine ⟨2+count,?_,?_,before,?_⟩
      · rw [Nat.mul_succ]
        omega
      · rw [eq]
        exact Or.inr ⟨failed.status,failed.precision,failed.pc,failed.flag,failed.bits⟩
      · rw [eq];exact nq

end SchurFormal.InverseSolveVM
