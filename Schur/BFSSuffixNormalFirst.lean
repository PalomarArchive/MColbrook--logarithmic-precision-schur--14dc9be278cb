module
public import Schur.BFSSuffixNormalGuard
public import Schur.BFSLevelSuffixValuePrefix
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_normal_first_guards {inputOrder cap:ℕ}
    (k:LocalSplitKernel) (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState (levelProgram k)) (b:ℕ) (p:SuffixData) (total:ℕ)
    (ctx:SuffixContext k s b p) (layout:SuffixLayout p)
    (hpc:s.pc=controlLabel k 1100 (by decide))
    (hReturn:(runFrom (levelProgram k) A tape s total).pc=controlLabel k 1199 (by decide))
    (hStatus:(runFrom (levelProgram k) A tape s total).status=.running)
    (hSuccess:(runFrom (levelProgram k) A tape s total).naturals 23=0)
    (view:SuffixBuffer→Matrix (Fin p.n) (Fin p.n) ℂ) (hModel:SuffixMatrixModel p s.memory view):
    matrixMagnitudeSafe p.R (view .frame) ∧
      matrixMagnitudeSafe p.R (roundedMatrixMul b (view .basis) (view .frame)):=by
  have hY:=suffix_normal_forces_guard k A tape s s b p 0 total rfl hReturn hStatus hSuccess
    .frame ctx hpc (view .frame) (hModel .frame) (layout.scratch .frame)
  obtain ⟨yc,hyc,yf,yctx,ypc,youtside⟩:=suffix_guard_stage k .frame A tape s b p ctx hpc
    (view .frame) (hModel .frame) (layout.scratch .frame)
  let y:=runFrom (levelProgram k) A tape s yc
  have yp:y.pc=controlLabel k 1110 (by decide):=by simpa only [hY,ite_true,suffixGuardNext] using ypc
  have yModel:=suffix_model_after_guard p layout s.memory y.memory view hModel youtside
  let TM:=24*p.n^3+13*p.n^2+4*p.n+10
  let m:=runFrom (levelProgram k) A tape y TM
  have product:=suffix_multiply_stage k .basis A tape y b p yctx yp (view .basis) (view .frame)
    (yModel .basis) (yModel .frame) (layout.disjoint .basis .newBasis (by decide))
    (layout.disjoint .frame .newBasis (by decide))
  have execution:runFrom (levelProgram k) A tape s (yc+TM)=m:=runFrom_add A tape s yc TM
  have hQ:=suffix_normal_forces_guard k A tape s m b p (yc+TM) total execution hReturn hStatus hSuccess
    .basis product.2.1 product.2.2.1 (roundedMatrixMul b (view .basis) (view .frame))
      product.2.2.2.1 (layout.scratch .newBasis)
  exact ⟨hY,hQ⟩

end SchurFormal.BFSLevelVM
