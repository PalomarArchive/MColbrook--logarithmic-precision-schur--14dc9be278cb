module
public import Schur.BFSLevelControls
public import Schur.SubroutineFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

@[expose] def entrySetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 200 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
      (Function.update s.naturals 30 0) 31 1) 29 2) 23 0) 64 (s.naturals 0))
      68 (s.naturals 10)) 69 (s.naturals 11)) 70 (s.naturals 12)) 32 (s.naturals 26)
    reals := Function.update s.reals 16 (s.reals 8)
    memory := Function.update s.memory (s.naturals 26) (s.reals 8)}

theorem entry_setup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 0 (by decide)) (hs : s.status=.running) :
    runFrom (levelProgram k) A tape s 11=entrySetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,naturalOperation,hpc,hs,entrySetupAfter]
  all_goals funext r; simp [Function.update_apply,Fin.ext_iff]
  all_goals split_ifs <;> rfl

/-- The initializer call preserves the entire caller bank below 64. -/
theorem level_initialization_call {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (n frameBase source target : ℕ)
    (hpc : s.pc=(initializationEmbedding k).labels 0) (hs : s.status=.running)
    (hn : s.naturals 64=n) (hf : s.naturals 68=frameBase)
    (hsource : s.naturals 69=source) (htarget : s.naturals 70=target) :
    let e := initializationEmbedding k
    let u := projectState e.toRegisterEmbedding 0 s
    let T := 8*n*n+24*n+50
    StateRelation e.toRegisterEmbedding
      (runFrom BFSInitializationVM.initializationProgram A tape u T)
      (runFrom (levelProgram k) A tape s T) ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<64 →
        (runFrom (levelProgram k) A tape s T).naturals r=s.naturals r) ∧
      ∀r : Fin (levelProgram k).realRegisters,r.val<16 →
        (runFrom (levelProgram k) A tape s T).reals r=s.reals r := by
  dsimp only
  let e := initializationEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  let T := 8*n*n+24*n+50
  have hRun := BFSInitializationVM.initialization_entry_return A tape u n frameBase source target
    rfl hs hn hf hsource htarget
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have hPrefix : ∀j,j<T → (runFrom BFSInitializationVM.initializationProgram A tape u j).pc≠90 := hRun.2.2.2.2.2
  have href := runFrom_subroutine e A tape u s hrel T (fun j hj _ => hPrefix j hj)
  refine ⟨href,?_,?_⟩
  · intro r hr
    exact subroutine_natural_frame e A tape u s hrel T (fun j hj => hPrefix j hj) r (by
      intro i heq
      have hv := congrArg Fin.val heq
      change 64+i.val=r.val at hv
      omega)
  · intro r hr
    exact subroutine_real_frame e A tape u s hrel T (fun j hj => hPrefix j hj) r (by
      intro i heq
      have hv := congrArg Fin.val heq
      change 16+i.val=r.val at hv
      omega)

end SchurFormal.BFSLevelVM
