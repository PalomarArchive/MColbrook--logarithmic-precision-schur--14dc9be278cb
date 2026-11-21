module
public import Schur.BFSSuffixNormalGuard
public import Schur.BFSLevelSuffixValueTail
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_normal_tail_guards {inputOrder cap:ℕ}
    (k:LocalSplitKernel) (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (initial s:MachineState (levelProgram k)) (b:ℕ) (p:SuffixData) (before total:ℕ)
    (hbefore:runFrom (levelProgram k) A tape initial before=s)
    (ctx:SuffixContext k s b p) (layout:SuffixLayout p)
    (hpc:s.pc=controlLabel k 1127 (by decide))
    (hReturn:(runFrom (levelProgram k) A tape initial total).pc=controlLabel k 1199 (by decide))
    (hStatus:(runFrom (levelProgram k) A tape initial total).status=.running)
    (hSuccess:(runFrom (levelProgram k) A tape initial total).naturals 23=0)
    (view:SuffixBuffer→Matrix (Fin p.n) (Fin p.n) ℂ) (hModel:SuffixMatrixModel p s.memory view):
    matrixMagnitudeSafe p.R (roundedMatrixMul b (view .adjoint) (view .schur)) ∧
      matrixMagnitudeSafe p.R (roundedMatrixMul b
        (roundedMatrixMul b (view .adjoint) (view .schur)) (view .frame)):=by
  let TM:=24*p.n^3+13*p.n^2+4*p.n+10
  let l:=runFrom (levelProgram k) A tape s TM
  let L:=roundedMatrixMul b (view .adjoint) (view .schur)
  let vL:=Function.update view .left L
  have productL:=suffix_multiply_stage k .left A tape s b p ctx hpc (view .adjoint) (view .schur)
    (hModel .adjoint) (hModel .schur) (layout.disjoint .adjoint .left (by decide))
    (layout.disjoint .schur .left (by decide))
  have lc:SuffixContext k l b p:=productL.2.1
  have lModel:SuffixMatrixModel p l.memory vL:=suffix_model_after_store p layout s.memory l.memory
    view .left L hModel productL.2.2.2.1 productL.2.2.2.2
  have lRun:runFrom (levelProgram k) A tape initial (before+TM)=l:=by rw [runFrom_add,hbefore]
  have hL:=suffix_normal_forces_guard k A tape initial l b p (before+TM) total lRun hReturn hStatus hSuccess
    .left lc productL.2.2.1 L productL.2.2.2.1 (layout.scratch .left)
  obtain ⟨lgc,hlgc,lf,lctx,lpc,loutside⟩:=suffix_guard_stage k .left A tape l b p lc productL.2.2.1
    L productL.2.2.2.1 (layout.scratch .left)
  let gl:=runFrom (levelProgram k) A tape l lgc
  have glp:gl.pc=controlLabel k 1141 (by decide):=by simpa only [hL,ite_true,suffixGuardNext] using lpc
  have glModel:=suffix_model_after_guard p layout l.memory gl.memory vL lModel loutside
  let raw:=roundedMatrixMul b L (view .frame)
  let r:=runFrom (levelProgram k) A tape gl TM
  have productR:=suffix_multiply_stage k .raw A tape gl b p lctx glp L (view .frame)
    (by simpa [vL,suffixBase,suffixMultiplyLeft,suffixMultiplyRight,Function.update_apply] using glModel .left)
    (by simpa [vL,suffixBase,suffixMultiplyLeft,suffixMultiplyRight,Function.update_apply] using glModel .frame)
    (layout.disjoint .left .raw (by decide)) (layout.disjoint .frame .raw (by decide))
  have rRun:runFrom (levelProgram k) A tape initial (((before+TM)+lgc)+TM)=r:=by
    rw [runFrom_add A tape initial ((before+TM)+lgc) TM,
      runFrom_add A tape initial (before+TM) lgc,lRun]
  have hRaw:=suffix_normal_forces_guard k A tape initial r b p (((before+TM)+lgc)+TM) total rRun
    hReturn hStatus hSuccess .raw productR.2.1 productR.2.2.1 raw productR.2.2.2.1 (layout.scratch .raw)
  exact ⟨hL,hRaw⟩

end SchurFormal.BFSLevelVM
