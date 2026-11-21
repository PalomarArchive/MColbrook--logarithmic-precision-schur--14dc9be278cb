module
public import Schur.InverseSolveControlBounds
public import Schur.InverseSolveDivisionBounds
public import Schur.InverseSolveRows
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

theorem solve_row_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase M : ℕ) (i j : Fin width)
    (ready : SolveRowsReady s b width rbase ubase xbase j (i.val+1))
    (hM : 2≤M) (hNat : ∀ a,s.naturals a≤M)
    (hR : rbase+2*width*width≤M) (hU : ubase+2*width*width≤M) (hX : xbase+2*width*width≤M) :
    ∃ steps≤24*(width-(i.val+1))+44,
      let out:=runFrom solveProgram A tape s steps
      ((SolveRowsReady out b width rbase ubase xbase j i.val ∧ out.usedBits=s.usedBits) ∨ SolveStopped s out b) ∧
      (∀ t,t≤steps → ∀ r,(runFrom solveProgram A tape s t).naturals r≤M^(2^24)) ∧
      (∀ r,out.naturals r≤M) := by
  let count:=width-(i.val+1)
  have hw : width≤M :=by rw [←ready.context.order];exact hNat 32
  let p:=solveRowStart s width ubase i.val j.val
  have ep : runFrom solveProgram A tape s 10=p:=solve_row_start_steps A tape s b width rbase ubase xbase i.val j.val
    ready.context ready.pc ready.remaining ready.column
  have rp:=solve_row_start_ready s b width rbase ubase xbase i.val j.val ready.context ready.column
  have np : ∀r,p.naturals r≤M:=solve_row_start_naturals s width ubase M i j hNat hw hU
  let q:=runFrom solveProgram A tape p (24*count)
  have rq : SolveInnerReady q b width rbase ubase xbase i.val j.val width := by
    dsimp only [q]
    rw [solve_inner_loop_steps A tape p b width rbase ubase xbase i.val j.val (i.val+1) count rp (by dsimp [count];omega)]
    have eq : i.val+1+count=width:=by dsimp [count];have hh:=i.isLt;omega
    simpa only [eq] using solve_inner_loop_ready p b width rbase ubase xbase i.val j.val (i.val+1) count rp
  have ib:=solve_inner_loop_natural_bounds A tape p b width rbase ubase xbase i.val j.val (i.val+1) count M
    rp i.isLt j.isLt (by dsimp [count];omega) hM np hR hX
  have nq : ∀r,q.naturals r≤M:=ib.2
  let r:=solveDivideStart q width rbase i.val
  have er : runFrom solveProgram A tape q 10=r:=solve_divide_start_steps A tape q b width rbase ubase xbase i.val j.val rq
  have cr:=solve_divide_start_context q b width rbase ubase xbase i.val rq.context
  have nr : ∀a,r.naturals a≤M:=solve_divide_start_naturals q width rbase M i nq hR
  obtain ⟨dt,hdt,ft,tpc,db,nt⟩:=solve_division_natural_bounds A tape r b M rfl cr.status cr.precision (by omega) nr
  let t:=runFrom solveProgram A tape r dt
  have ct : SolveContext t b width rbase ubase xbase:=solve_division_context r t b width rbase ubase xbase cr ft
  have ti : t.naturals 38=i.val :=by
    rw [ft.naturals 38 (by decide)]
    change q.naturals 38=i.val
    exact rq.row
  have tj : t.naturals 36=j.val :=by
    rw [ft.naturals 36 (by decide)]
    change q.naturals 36=j.val
    exact rq.column
  have qb : q.usedBits=s.usedBits :=by
    dsimp only [q]
    rw [solve_inner_loop_steps A tape p b width rbase ubase xbase i.val j.val (i.val+1) count rp (by dsimp [count];omega)]
    exact (solve_inner_loop_metadata p b width rbase xbase i.val j.val (i.val+1) count).2.2
  have tb : t.usedBits=s.usedBits:=ft.bits.trans qb
  have initialRun : runFrom solveProgram A tape s (10+(24*count+(10+dt)))=t :=by
    rw [runFrom_add,ep,runFrom_add,runFrom_add,er]
  have through (last : ℕ) (hlast : last≤10) :
      ∀ k,k≤10+(24*count+(10+(dt+last))) → ∀ a,
        (runFrom solveProgram A tape s k).naturals a≤M^(2^24) := by
    have first:=solve_control_prefix_naturals A tape s M hM hNat
    have prep:=solve_control_prefix_naturals A tape q M hM nq
    have final:=solve_control_prefix_naturals A tape t M hM nt
    have divpre : ∀k,k≤dt → ∀a,(runFrom solveProgram A tape r k).naturals a≤M^(2^24) :=
      fun k hk a=>(db k hk a).trans (Nat.le_self_pow (by decide) M)
    have bt:=prefix_naturals_append A tape r t dt last (M^(2^24)) rfl divpre (fun k hk=>final k (by omega))
    have br:=prefix_naturals_append A tape q r 10 (dt+last) (M^(2^24)) er (fun k hk=>prep k (by omega)) bt
    have bq:=prefix_naturals_append A tape p q (24*count) (10+(dt+last)) (M^(2^24)) rfl ib.1 br
    exact prefix_naturals_append A tape s p 10 (24*count+(10+(dt+last))) (M^(2^24)) ep
      (fun k hk=>first k (by omega)) bq
  by_cases zero : t.naturals 3=0
  · let out:=solveStoreFinish t width xbase i.val j.val
    have eo : runFrom solveProgram A tape s (10+(24*count+(10+(dt+10))))=out :=by
      rw [show 10+(24*count+(10+(dt+10)))=(10+(24*count+(10+dt)))+10 by omega,runFrom_add,initialRun]
      exact solve_store_finish_steps A tape t b width rbase ubase xbase i.val j.val ct tpc zero ti tj
    have co:=solve_store_finish_context t b width rbase ubase xbase i.val j.val ct
    refine ⟨10+(24*count+(10+(dt+10))),by dsimp [count];omega,?_,through 10 (by omega),?_⟩
    · rw [eo]
      exact Or.inl ⟨⟨co,rfl,by simp [out,solveStoreFinish],by simpa [out,solveStoreFinish] using tj⟩,tb⟩
    · rw [eo]
      exact solve_store_finish_naturals t width xbase M i j nt hw hX
  · let out:=solveRejected t
    have eo : runFrom solveProgram A tape s (10+(24*count+(10+(dt+3))))=out :=by
      rw [show 10+(24*count+(10+(dt+3)))=(10+(24*count+(10+dt)))+3 by omega,runFrom_add,initialRun]
      exact solve_reject_steps A tape t tpc ct.status zero ct.one
    refine ⟨10+(24*count+(10+(dt+3))),by dsimp [count];omega,?_,through 3 (by omega),?_⟩
    · rw [eo]
      exact Or.inr ⟨ct.status,ct.precision,rfl,by simp [out,solveRejected],tb⟩
    · rw [eo]
      exact solve_rejected_naturals t M (by omega) nt

end SchurFormal.InverseSolveVM
