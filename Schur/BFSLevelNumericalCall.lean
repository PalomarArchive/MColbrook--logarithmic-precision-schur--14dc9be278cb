module
public import Schur.BFSLevelCounterFrame
public import Schur.BFSLevelReturns
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[simp] theorem level_numerical_return (k : LocalSplitKernel) :
    (levelProgram k).code ((numericalEmbedding k).labels k.returnLabel)=
      .jump (controlLabel k 74 (by decide)) := by
  have h := level_return_code k
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,
      markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,
      guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,
      multiplyLeftBlock k,multiplyRawBlock k] [] (numericalBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 74 (by decide)))

/-- An active return from the real numerical instruction program returns its
literal data to the caller and preserves every outer register. -/
theorem level_numerical_call {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (T : ℕ)
    (hpc : s.pc=controlLabel k 1200 (by decide))
    (hret : (runFrom k.program A tape
      (projectState (numericalEmbedding k).toRegisterEmbedding 0 s) T).pc=k.returnLabel)
    (hs : (runFrom k.program A tape
      (projectState (numericalEmbedding k).toRegisterEmbedding 0 s) T).status=.running) :
    let e := numericalEmbedding k
    let u := projectState e.toRegisterEmbedding 0 s
    let v := runFrom k.program A tape u T
    let f := runFrom (levelProgram k) A tape s (T+1)
    f.pc=controlLabel k 74 (by decide) ∧ f.status=.running ∧
      f.memory=v.memory ∧ f.precision=v.precision ∧ f.usedBits=v.usedBits ∧
      (∀i,f.naturals (e.naturals i)=v.naturals i) ∧ (∀i,f.reals (e.reals i)=v.reals i) ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<64 → f.naturals r=s.naturals r) ∧
      (∀r : Fin (levelProgram k).realRegisters,r.val<32 → f.reals r=s.reals r) ∧
      CounterFrame k s f := by
  dsimp only
  let e := numericalEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  let v := runFrom k.program A tape u T
  let middle := runFrom (levelProgram k) A tape s T
  have hpref := runFrom_prefix_avoids_halt A tape u T hs k.returnLabel k.returnBase k.returnCode
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have href := runFrom_subroutine e A tape u s hrel T (fun j hj _=>hpref j hj)
  rcases href with ⟨hMidPC,hMidReal,hMidNat,hMidMemory,hMidPrecision,hMidBits,hMidStatus⟩
  have hPC : middle.pc=e.labels k.returnLabel := hMidPC.trans (congrArg e.labels hret)
  have hStatus : middle.status=.running := hMidStatus.trans hs
  have hNat : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<64 → middle.naturals r=s.naturals r := by
    intro r hr
    exact subroutine_natural_frame e A tape u s hrel T (fun j hj=>hpref j hj) r (by
      intro i heq; have hv:=congrArg Fin.val heq; change 64+i.val=r.val at hv; omega)
  have hReal : ∀r : Fin (levelProgram k).realRegisters,r.val<32 → middle.reals r=s.reals r := by
    intro r hr
    exact subroutine_real_frame e A tape u s hrel T (fun j hj=>hpref j hj) r (by
      intro i heq; have hv:=congrArg Fin.val heq; change 32+i.val=r.val at hv; omega)
  let final : MachineState (levelProgram k) := {middle with pc:=controlLabel k 74 (by decide)}
  have hFinish : runFrom (levelProgram k) A tape middle 1=final := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC,hStatus,final,e]
  have hRun : runFrom (levelProgram k) A tape s (T+1)=final := by rw [runFrom_add,hFinish]
  rw [hRun]
  exact ⟨rfl,hStatus,hMidMemory,hMidPrecision,hMidBits,hMidNat,hMidReal,hNat,hReal,
    hNat 58 (by change (58:ℕ)<64; decide),hNat 59 (by change (59:ℕ)<64; decide)⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
