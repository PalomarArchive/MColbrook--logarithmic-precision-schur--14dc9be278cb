module
public import Schur.NativeCircuitCompilerNodePrefix

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {bound : (Fin 3 → ℕ) → ℕ}

theorem node_return_step (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3 → Fin B) (dst : Fin B) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (nodeProgram B ev sources dst))
    (hpc : s.pc=(nodeEmbedding B ev sources dst).labels ev.returnPC)
    (hs : s.status=.running) :
    transition (nodeProgram B ev sources dst) A tape s={s with pc:=nodeSave B ev} := by
  exact finiteBlock_return_step (shape := nodeShape B ev) ev.program.constants
    (nodeFallback B ev sources dst) [] [] (nodeBlock B ev) (by intro b hb;simp at hb) A tape s hpc hs

theorem nodeProgram_evaluate (B : ℕ) (hB : 3  ≤  B)
    (ev : Evaluator value safe bound) (sources : Fin 3 → Fin B) (dst : Fin B)
    (hdst : 3  ≤  dst.val) (values : Fin B → ℕ)
    (hSafe : safe (fun i=>values (sources i))) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (nodeProgram B ev sources dst)) (hpc : s.pc=0)
    (hs : s.status=.running)
    (hvalues : ∀i,s.naturals (nodeTable B ev i)=values i) :
    ∃steps,steps  ≤  bound (fun i=>values (sources i))+6 ∧
      TableResult B (by dsimp [nodeProgram,linkedProgram,nodeShape];omega) (nodeReturn B ev)
        s (runFrom (nodeProgram B ev sources dst) A tape s steps)
          (Function.update values dst (value (fun i=>values (sources i)))) := by
  let prepared:=nodePrepared B ev sources dst s
  have hprivate : ∀i:Fin 3,∀j,
      (nodeEmbedding B ev sources dst).naturals j ≠
        inputRegister (nodeProgram B ev sources dst) i := by
    intro i j heq
    have hv:=congrArg Fin.val heq
    change B+1+j.val=i.val at hv
    omega
  have hargs : ∀i:Fin 3,prepared.naturals
      ((nodeEmbedding B ev sources dst).naturals (inputRegister ev.program i))=values (sources i) :=
    fun i=>(nodePrepared_arguments B ev sources dst s i).trans (hvalues (sources i))
  obtain ⟨ks,hks,hcall,houtside⟩:=evaluator_private_subroutine_call ev
    (nodeEmbedding B ev sources dst) (fun pc h=>h) hprivate
    (fun i=>values (sources i)) hSafe A tape prepared rfl hs hargs
  let t1:=runFrom (nodeProgram B ev sources dst) A tape prepared ks
  let t2 : MachineState (nodeProgram B ev sources dst):={t1 with pc:=nodeSave B ev}
  have hrunNative : runFrom (nodeProgram B ev sources dst) A tape s (4+ks)=t1 := by
    rw [runFrom_add,nodePrefix_steps B ev sources dst A tape s hpc hs]
  have hjump : runFrom (nodeProgram B ev sources dst) A tape t1 1=t2 :=
    node_return_step B ev sources dst A tape t1 hcall.pc hcall.status
  have hzero : t2.naturals (nodeZero B ev)=0 := by
    exact (houtside _ (fun j=>(nodeZero_ne_native B ev j).symm)).trans
      (nodePrepared_zero B ev sources dst s)
  have htable : ∀i,t2.naturals (nodeTable B ev i)=values i := by
    intro i
    exact (houtside _ (fun j=>(nodeTable_ne_native B ev i j).symm)).trans
      ((nodePrepared_table B ev sources dst s i).trans (hvalues i))
  have hcode : (nodeProgram B ev sources dst).code t2.pc=
      .naturalArithmetic .add (nodeTable B ev dst) (nodeNaturals B ev ev.output)
        (nodeZero B ev) (nodeReturn B ev) := node_program_save B ev sources dst
  have hs2 : t2.status = .running := hcall.status
  have hsave:=naturalArithmetic_result A tape t2 hcall.status .add
    (nodeTable B ev dst) (nodeNaturals B ev ev.output) (nodeZero B ev)
    (nodeReturn B ev) hdst hcode (by simp)
  have houtput : t2.naturals (nodeNaturals B ev ev.output)=value (fun i=>values (sources i)) :=
    hcall.value
  have hsavevalue : (transition (nodeProgram B ev sources dst) A tape t2).naturals
      (nodeTable B ev dst)=value (fun i=>values (sources i)) := by
    simpa only [naturalOperation,houtput,hzero,Nat.add_zero] using hsave.value
  have hrun : runFrom (nodeProgram B ev sources dst) A tape s (4+ks+1+1)=
      transition (nodeProgram B ev sources dst) A tape t2 := by
    rw [runFrom_add,runFrom_add,hrunNative,hjump]
    rfl
  refine ⟨4+ks+1+1,by omega,?_⟩
  rw [hrun]
  refine ⟨hsave.pc,hsave.status,?_,?_⟩
  · intro i
    change (transition (nodeProgram B ev sources dst) A tape t2).naturals (nodeTable B ev i) =
      Function.update values dst (value (fun j => values (sources j))) i
    by_cases hi:i=dst
    · subst i
      simpa only [Function.update_self] using hsavevalue
    · have hne : nodeTable B ev i ≠ nodeTable B ev dst := by
        intro heq
        apply hi
        have hv : i.val = dst.val := congrArg (fun r : Fin ((nodeShape B ev).extraNaturals+3) => r.val) heq
        exact Fin.ext hv
      simpa [transition,hs2,hcode,naturalOperation,
        Function.update_apply,hne,hi] using htable i
  · exact ((nodePrepared_frame B hB ev sources dst s).trans hcall.frame).trans
      ((NaturalFrame.change_pc t1 _).trans hsave.frame)

@[expose] def nodeTableEvaluator (B : ℕ) (hB : 3  ≤  B)
    (ev : Evaluator value safe bound) (sources : Fin 3 → Fin B)
    (dst : Fin B) (hdst : 3  ≤  dst.val) :
    TableEvaluator B
      (fun values=>Function.update values dst (value (fun i=>values (sources i))))
      (fun values=>safe (fun i=>values (sources i)))
      (fun values=>bound (fun i=>values (sources i))+6) where
  program:=nodeProgram B ev sources dst
  tableFits:=by dsimp [nodeProgram,linkedProgram,nodeShape];omega
  returnPC:=nodeReturn B ev
  returnCode:=node_program_return B ev sources dst
  scalar:=nodeProgram_scalar B ev sources dst
  correct:=nodeProgram_evaluate B hB ev sources dst hdst

#print axioms node_return_step
#print axioms nodeProgram_evaluate
#print axioms nodeTableEvaluator
end SchurFormal.NativeControl.Compiler
