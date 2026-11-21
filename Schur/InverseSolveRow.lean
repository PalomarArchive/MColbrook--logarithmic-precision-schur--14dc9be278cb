module
public import Schur.InverseSolveRowControl
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

@[expose] noncomputable def solveRowPairs (width rbase xbase : ℕ)
    (memory : ℕ→BinaryFloat) (i j : Fin width) : List (ℂ × ℂ) :=
  List.ofFn (fun k : Fin (width-(i.val+1)) =>
    (memoryComplex memory rbase width i.val (i.val+1+k.val),
      memoryComplex memory xbase width (i.val+1+k.val) j.val))

structure SolveRowSuccess (initial current : MachineState solveProgram)
    (b width rbase ubase xbase : ℕ) (i j : Fin width) : Prop where
  context : SolveContext current b width rbase ubase xbase
  pc : current.pc=7
  remaining : current.naturals 37=i.val
  column : current.naturals 36=j.val
  bits : current.usedBits=initial.usedBits
  value : memoryComplex current.memory xbase width i.val j.val=
    inverseRowSolve b (memoryComplex initial.memory rbase width i.val i.val)
      (memoryComplex initial.memory ubase width i.val j.val)
      (solveRowPairs width rbase xbase initial.memory i j)
  memory : ∀ a,a≠address xbase width i.val j.val → a≠address xbase width i.val j.val+1 →
    current.memory a=initial.memory a

structure SolveRowFailure (initial current : MachineState solveProgram) (b : ℕ) : Prop where
  status : current.status=.running
  precision : current.precision=some b
  pc : current.pc=300
  flag : current.naturals 47=1
  bits : current.usedBits=initial.usedBits
  memory : current.memory=initial.memory

@[expose] noncomputable def SolveRowOutcome (initial current : MachineState solveProgram)
    (b width rbase ubase xbase : ℕ) (i j : Fin width) : Prop := by
  classical
  exact if qrRoundedAbsSq b (memoryComplex initial.memory rbase width i.val i.val)=0 then
    SolveRowFailure initial current b else SolveRowSuccess initial current b width rbase ubase xbase i j

theorem solve_row_step {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ) (i j : Fin width)
    (hc : SolveContext s b width rbase ubase xbase)
    (hpc : s.pc=7) (hi : s.naturals 37=i.val+1) (hj : s.naturals 36=j.val) :
    ∃ steps≤24*(width-(i.val+1))+44,
      SolveRowOutcome s (runFrom solveProgram A tape s steps) b width rbase ubase xbase i j := by
  let l := width-(i.val+1)
  let p := solveRowStart s width ubase i.val j.val
  have cp : SolveContext p b width rbase ubase xbase :=
    solve_row_start_context s b width rbase ubase xbase i.val j.val hc
  have ep : runFrom solveProgram A tape s 10=p :=
    solve_row_start_steps A tape s b width rbase ubase xbase i.val j.val hc hpc hi hj
  have rp : SolveInnerReady p b width rbase ubase xbase i.val j.val (i.val+1) :=
    solve_row_start_ready s b width rbase ubase xbase i.val j.val hc hj
  let q := solveInnerLoop b width rbase xbase i.val j.val (i.val+1) p l
  have hlength : i.val+1+l=width := by dsimp [l];have hh:=i.isLt;omega
  have eq : runFrom solveProgram A tape p (24*l)=q :=
    solve_inner_loop_steps A tape p b width rbase ubase xbase i.val j.val (i.val+1) l rp (by omega)
  have rq : SolveInnerReady q b width rbase ubase xbase i.val j.val width := by
    simpa only [hlength] using solve_inner_loop_ready p b width rbase ubase xbase i.val j.val (i.val+1) l rp
  have cq : SolveContext q b width rbase ubase xbase := rq.context
  have qm : q.memory=s.memory := (solve_inner_loop_metadata p b width rbase xbase i.val j.val (i.val+1) l).1
  have qb : q.usedBits=s.usedBits := (solve_inner_loop_metadata p b width rbase xbase i.val j.val (i.val+1) l).2.2
  have qa : solveAccumulator q=
      inverseAccumulate b (memoryComplex s.memory ubase width i.val j.val)
        (solveRowPairs width rbase xbase s.memory i j) := by
    have hv := solve_inner_loop_value p b width rbase xbase i.val j.val (i.val+1) l
    rw [solveAccum_eq_inverseAccumulate,solve_row_start_rhs] at hv
    exact hv
  let r := solveDivideStart q width rbase i.val
  have cr : SolveContext r b width rbase ubase xbase :=
    solve_divide_start_context q b width rbase ubase xbase i.val cq
  have er : runFrom solveProgram A tape q 10=r :=
    solve_divide_start_steps A tape q b width rbase ubase xbase i.val j.val rq
  have rz : (⟨realValue (r.reals 0),realValue (r.reals 1)⟩ : ℂ)=
      inverseAccumulate b (memoryComplex s.memory ubase width i.val j.val)
        (solveRowPairs width rbase xbase s.memory i j) :=
    (solve_divide_start_values q width rbase i.val).1.trans qa
  have rd : (⟨realValue (r.reals 2),realValue (r.reals 3)⟩ : ℂ)=
      memoryComplex s.memory rbase width i.val i.val := by
    have hv := (solve_divide_start_values q width rbase i.val).2
    rw [qm] at hv
    exact hv
  obtain ⟨dt,hdt,ht⟩ := solve_division_call A tape r b rfl cr.status cr.precision
  let t := runFrom solveProgram A tape r dt
  have ct : SolveContext t b width rbase ubase xbase :=
    solve_division_context r t b width rbase ubase xbase cr ht.1
  have tm : t.memory=s.memory := ht.1.memory.trans qm
  have tb : t.usedBits=s.usedBits := ht.1.bits.trans qb
  have ti : t.naturals 38=i.val := by
    rw [ht.1.naturals 38 (by decide)]
    change q.naturals 38=i.val
    exact rq.row
  have tj : t.naturals 36=j.val := by
    rw [ht.1.naturals 36 (by decide)]
    change q.naturals 36=j.val
    exact rq.column
  have tv : solveDivisionResult t=
      if qrRoundedAbsSq b (memoryComplex s.memory rbase width i.val i.val)=0 then none
      else some (inverseRowSolve b (memoryComplex s.memory rbase width i.val i.val)
        (memoryComplex s.memory ubase width i.val j.val)
        (solveRowPairs width rbase xbase s.memory i j)) := by
    have hv := ht.2.2
    rw [rz,rd] at hv
    exact hv
  have initialRun : runFrom solveProgram A tape s (10+(24*l+(10+dt)))=t := by
    rw [Operational.runFrom_add,ep,Operational.runFrom_add,eq,Operational.runFrom_add,er]
  by_cases hd : qrRoundedAbsSq b (memoryComplex s.memory rbase width i.val i.val)=0
  · have tf : t.naturals 3≠0 := by
      intro hz
      simp only [hd,ite_true,solveDivisionResult,hz,ite_true] at tv
      cases tv
    let out := solveRejected t
    have eout : runFrom solveProgram A tape s ((10+(24*l+(10+dt)))+3)=out := by
      rw [Operational.runFrom_add,initialRun]
      exact solve_reject_steps A tape t ht.2.1 ct.status tf ct.one
    refine ⟨(10+(24*l+(10+dt)))+3,by dsimp [l];omega,?_⟩
    rw [eout]
    simp only [SolveRowOutcome,hd,ite_true]
    exact ⟨ct.status,ct.precision,rfl,by simp [out,solveRejected],tb,tm⟩
  · have tf : t.naturals 3=0 := by
      by_contra hne
      simp only [ite_eq_right hd,solveDivisionResult,ite_eq_right hne] at tv
      cases tv
    have value : (⟨realValue (t.reals 13),realValue (t.reals 14)⟩ : ℂ)=
        inverseRowSolve b (memoryComplex s.memory rbase width i.val i.val)
          (memoryComplex s.memory ubase width i.val j.val)
          (solveRowPairs width rbase xbase s.memory i j) := by
      simpa only [ite_eq_right hd,solveDivisionResult,tf,ite_true,Option.some.injEq] using tv
    let out := solveStoreFinish t width xbase i.val j.val
    have co : SolveContext out b width rbase ubase xbase :=
      solve_store_finish_context t b width rbase ubase xbase i.val j.val ct
    have eout : runFrom solveProgram A tape s ((10+(24*l+(10+dt)))+10)=out := by
      rw [Operational.runFrom_add,initialRun]
      exact solve_store_finish_steps A tape t b width rbase ubase xbase i.val j.val ct ht.2.1 tf ti tj
    have result : SolveRowSuccess s out b width rbase ubase xbase i j :=
      ⟨co,rfl,by simp [out,solveStoreFinish],by simpa [out,solveStoreFinish] using tj,tb,
        (solve_store_value t width xbase i.val j.val).trans value,
        fun a hr him => (solve_store_memory t width xbase i.val j.val a hr him).trans (congrFun tm a)⟩
    refine ⟨(10+(24*l+(10+dt)))+10,by dsimp [l];omega,?_⟩
    rw [eout]
    simpa only [SolveRowOutcome,ite_eq_right hd] using result

end SchurFormal.InverseSolveVM
