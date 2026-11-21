module
public import Schur.BFSLevelCopyInputs
public import Schur.BFSLevelReturns
public import Schur.BFSLevelBranches
public import Schur.SubroutineFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem level_copy_call {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (c : CopyVM.Config)
    (hpc : s.pc=(copyEmbedding k).labels 0)
    (hInputs : CopyVM.Inputs (projectState (copyEmbedding k).toRegisterEmbedding 0 s) c) :
    let e := copyEmbedding k
    let u := projectState e.toRegisterEmbedding 0 s
    let T := (20*c.cols+4)*c.rows+5
    StateRelation e.toRegisterEmbedding (CopyVM.copyAfter u c) (runFrom (levelProgram k) A tape s T) ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 52≤r.val →
        (runFrom (levelProgram k) A tape s T).naturals r=s.naturals r) ∧
      ∀r : Fin (levelProgram k).realRegisters,r.val<16 ∨ 18≤r.val →
        (runFrom (levelProgram k) A tape s T).reals r=s.reals r := by
  dsimp only
  let e := copyEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  let T := (20*c.cols+4)*c.rows+5
  have hRun := CopyVM.copy_steps A tape u c hInputs rfl
  have hPrefix := CopyVM.copy_prefix_avoids_return A tape u c hInputs rfl
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have href := runFrom_subroutine e A tape u s hrel T (fun j hj _=>hPrefix j hj)
  rw [hRun] at href
  refine ⟨href,?_,?_⟩
  · intro r hr
    exact subroutine_natural_frame e A tape u s hrel T (fun j hj=>hPrefix j hj) r (by
      intro i heq
      have hv := congrArg Fin.val heq
      change 32+i.val=r.val at hv
      have hi : i.val<20 := i.isLt
      rcases hr with hr|hr <;> omega)
  · intro r hr
    exact subroutine_real_frame e A tape u s hrel T (fun j hj=>hPrefix j hj) r (by
      intro i heq
      have hv := congrArg Fin.val heq
      change 16+i.val=r.val at hv
      have hi : i.val<2 := i.isLt
      rcases hr with hr|hr <;> omega)

/-- Extraction reaches the endpoint-loading phase through the actual linked copy
and its two dispatch instructions. No separation assumption is needed for return. -/
theorem extraction_to_cells {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 30 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let m := s.naturals 5
    let first := extractSetupAfter k s
    let middle := runFrom (levelProgram k) A tape first ((20*m+4)*m+5)
    runFrom (levelProgram k) A tape s ((20*m+4)*m+18)=
      {middle with pc:=controlLabel k 41 (by decide)} := by
  dsimp only
  let m := s.naturals 5
  let c := FrameStorage.blockExtractConfig (s.naturals 0) m (s.naturals 9) (s.naturals 14) (s.naturals 3)
  let first := extractSetupAfter k s
  let u := projectState (copyEmbedding k).toRegisterEmbedding 0 first
  let T := (20*m+4)*m+5
  let middle := runFrom (levelProgram k) A tape first T
  have hSetup := extractSetup_steps k A tape s hpc hs hz h1 h2
  have hCall := level_copy_call k A tape first c rfl (extractSetup_copy_inputs k s hs)
  rcases hCall with ⟨hrel,hNatural,hReal⟩
  rcases hrel with ⟨hMidPC,hMidReal,hMidNat,hMem,hPrecision,hBits,hStatus⟩
  have hPC : middle.pc=controlLabel k 370 (by decide) := by
    rw [(CopyVM.copyAfter_frame u c).1] at hMidPC
    exact hMidPC
  have hsMid : middle.status=.running := hStatus.trans ((CopyVM.copyAfter_frame u c).2.2.2.trans hs)
  have hPhase : middle.naturals 24=0 := by
    have h := hNatural 24 (Or.inl (by change (24:ℕ)<32; decide))
    change middle.naturals 24=first.naturals 24 at h
    rw [h]
    simp [first,extractSetupAfter,Function.update_apply,Fin.ext_iff]
  have hZero : middle.naturals 30=0 := by
    have h := hNatural 30 (Or.inl (by change (30:ℕ)<32; decide))
    change middle.naturals 30=first.naturals 30 at h
    rw [h]
    simpa [first,extractSetupAfter,Function.update_apply,Fin.ext_iff] using hz
  have hFinish : runFrom (levelProgram k) A tape middle 2=
      {middle with pc:=controlLabel k 41 (by decide)} := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC,hsMid,hPhase,hZero]
  have hTime : (20*m+4)*m+18=11+T+2 := by dsimp [T]; omega
  rw [hTime,runFrom_add,runFrom_add,hSetup,hFinish]

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
