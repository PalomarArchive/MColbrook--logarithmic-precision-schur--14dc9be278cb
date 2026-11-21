module
public import Schur.BFSLevelSuffixGuardStage
public import Schur.BFSLevelSuffixTotalFrame
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_normal_forces_guard {inputOrder cap:ℕ}
    (k:LocalSplitKernel) (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (initial current:MachineState (levelProgram k)) (b:ℕ) (p:SuffixData) (before total:ℕ)
    (hbefore:runFrom (levelProgram k) A tape initial before=current)
    (hReturn:(runFrom (levelProgram k) A tape initial total).pc=controlLabel k 1199 (by decide))
    (hStatus:(runFrom (levelProgram k) A tape initial total).status=.running)
    (hSuccess:(runFrom (levelProgram k) A tape initial total).naturals 23=0)
    (site:SuffixGuardSite) (ctx:SuffixContext k current b p)
    (hpc:current.pc=controlLabel k (suffixSetupStart (.guard site)) (suffixSetupStart_le _))
    (C:Matrix (Fin p.n) (Fin p.n) ℂ)
    (hmem:MultiplyVM.memoryMatrix p.n (suffixGuardBase p site) current.memory=C)
    (hEnd:suffixGuardBase p site+2*p.n*p.n≤p.scratch):matrixMagnitudeSafe p.R C:=by
  by_contra bad
  obtain ⟨gc,hgc,gframe,gctx,gpc,goutside⟩:=suffix_guard_stage k site A tape current b p ctx hpc C hmem hEnd
  let g:=runFrom (levelProgram k) A tape current gc
  have failed:g.pc=controlLabel k 1198 (by decide):=by simpa only [bad,ite_false] using gpc
  have finish:runFrom (levelProgram k) A tape g 1=exceptionFlagAfter k g:=
    exceptionFlag_steps k A tape g failed gctx.status gctx.zero gctx.one gctx.two
  have execution:runFrom (levelProgram k) A tape initial ((before+gc)+1)=exceptionFlagAfter k g:=by
    rw [runFrom_add,runFrom_add,hbefore,finish]
  have returnPC:(runFrom (levelProgram k) A tape initial ((before+gc)+1)).pc=controlLabel k 1199 (by decide):=by
    rw [execution]
    rfl
  have returnStatus:(runFrom (levelProgram k) A tape initial ((before+gc)+1)).status=.running:=by
    rw [execution]
    exact gctx.status
  have clock:=active_return_time_unique A tape initial (controlLabel k 1199 (by decide)) 30
    (level_code_1199 k) ((before+gc)+1) total returnPC returnStatus hReturn hStatus
  have same:runFrom (levelProgram k) A tape initial total=exceptionFlagAfter k g:=by
    rw [←clock]
    exact execution
  have flag:(exceptionFlagAfter k g).naturals 23=1:=by simp [exceptionFlagAfter]
  rw [same] at hSuccess
  omega

end SchurFormal.BFSLevelVM
