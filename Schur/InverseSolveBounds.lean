module
public import Schur.InverseSolveColumnsBounds
public import Schur.InverseSolveKernel
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem solve_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 32=width) (hr : s.naturals 33=rbase)
    (hu : s.naturals 34=ubase) (hx : s.naturals 35=xbase)
    (hM : 2≤M) (hNat : ∀ a,s.naturals a≤M)
    (hR : rbase+2*width*width≤M) (hU : ubase+2*width*width≤M) (hX : xbase+2*width*width≤M) :
    ∃ steps≤128*(width+1)^3,
      let out:=runFrom solveProgram A tape s steps
      out.pc=300 ∧ out.status=.running ∧
      (∀ r,out.naturals r≤M) ∧
      ∀ t,t≤steps → ∀ r,(runFrom solveProgram A tape s t).naturals r≤M^(2^24) := by
  let p:=solveInitialize s
  have ep : runFrom solveProgram A tape s 5=p:=solve_initialize_steps A tape s hpc hs
  have cp:=solve_initialize_context s b width rbase ubase xbase hs hp hw hr hu hx
  have np : ∀r,p.naturals r≤M:=solve_initialize_naturals s M hM hNat
  obtain ⟨count,hcount,outcome,colPre,nq⟩:=solve_columns_natural_bounds A tape p b width rbase ubase xbase 0 width M cp rfl
    (by simp [p,solveInitialize]) (by omega) hM np hR hU hX
  let q:=runFrom solveProgram A tape p count
  have eq : runFrom solveProgram A tape s (5+count)=q:=by rw [runFrom_add,ep]
  have startPre:=solve_control_prefix_naturals A tape s M hM hNat
  have before:=prefix_naturals_append A tape s p 5 count (M^(2^24)) ep (fun t ht=>startPre t (by omega)) colPre
  rcases outcome with normal | failed
  · have eo : runFrom solveProgram A tape s (5+count+1)={q with pc:=300}:=by
      rw [runFrom_add,eq]
      exact solve_return_steps A tape q width normal.2.1 normal.1.status normal.1.order
        (by simpa only [Nat.zero_add] using normal.2.2.1)
    refine ⟨5+count+1,?_,?_,?_,?_,?_⟩
    · exact (show 5+count+1≤((24*width+44)*width+4)*width+6 by omega).trans (solve_steps_bound width)
    · rw [eo]
    · rw [eo];exact normal.1.status
    · rw [eo];exact nq
    · exact prefix_naturals_append A tape s q (5+count) 1 (M^(2^24)) eq before
        (fun t ht=>solve_control_prefix_naturals A tape q M hM nq t (by omega))
  · refine ⟨5+count,?_,?_,?_,?_,before⟩
    · exact (show 5+count≤((24*width+44)*width+4)*width+6 by omega).trans (solve_steps_bound width)
    · rw [eq];exact failed.pc
    · rw [eq];exact failed.status
    · rw [eq];exact nq

end SchurFormal.InverseSolveVM
