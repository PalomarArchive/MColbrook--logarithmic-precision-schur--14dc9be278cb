module
public import Schur.BFSLevelSuffixGuardStage
public import Schur.BFSLevelSuffixFinalStages
public import Schur.BFSLevelSuffixTotalFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_raw_guard_total {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (layout : SuffixLayout p)
    (hpc : s.pc=controlLabel k 1145 (by decide)) :
    ∃steps≤64*(p.n+1)^2,
      SuffixTotalReturn k s (runFrom (levelProgram k) A tape s steps) b p := by
  let C:=MultiplyVM.memoryMatrix p.n p.raw s.memory
  obtain ⟨gc,hgc,gf,gctx,gpc,goutside⟩:=suffix_guard_stage k .raw A tape s b p ctx hpc C rfl (layout.scratch .raw)
  let g:=runFrom (levelProgram k) A tape s gc
  by_cases good : matrixMagnitudeSafe p.R C
  · have gp : g.pc=controlLabel k 1155 (by decide):=by simpa only [good,ite_true,suffixGuardNext] using gpc
    let T:=10*p.n*p.n+8*p.n+11
    let m:=runFrom (levelProgram k) A tape g T
    have mask:=suffix_mask_stage k A tape g b p gctx gp
    have mc : SuffixContext k m b p:=mask.2.1
    have finish : runFrom (levelProgram k) A tape m 7=swapOutputsAfter k m:=
      swapOutputs_steps k A tape m mask.2.2.1 mc.status mc.zero mc.one mc.two
    have result:=SuffixTotalReturn.prepend k g m (swapOutputsAfter k m) b p mask.1
      (suffix_success_return k m b p mc) (fun a ha=>mask.2.2.2 a ha.raw)
    have total:=SuffixTotalReturn.prepend k s g (swapOutputsAfter k m) b p gf result
      (fun a ha=>goutside a ha.scratch)
    have execution : runFrom (levelProgram k) A tape s (gc+(T+7))=swapOutputsAfter k m:=by
      rw [Operational.runFrom_add,Operational.runFrom_add]
      exact finish
    refine ⟨gc+(T+7),by dsimp [T];nlinarith,?_⟩
    rw [execution]
    exact total
  · have gp : g.pc=controlLabel k 1198 (by decide):=by simpa only [good,ite_false] using gpc
    have finish : runFrom (levelProgram k) A tape g 1=exceptionFlagAfter k g:=
      exceptionFlag_steps k A tape g gp gctx.status gctx.zero gctx.one gctx.two
    refine ⟨gc+1,by nlinarith,?_⟩
    rw [Operational.runFrom_add,finish]
    exact SuffixTotalReturn.prepend k s g _ b p gf (suffix_exception_return k g b p gctx)
      (fun a ha=>goutside a ha.scratch)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
