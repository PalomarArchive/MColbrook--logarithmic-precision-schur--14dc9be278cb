module
public import Schur.BFSLevelSuffixValueResult
public import Schur.BFSLevelSuffixMultiplyStage
public import Schur.BFSLevelSuffixFinalStages
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.SubdivisionValue
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_value_tail {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (layout : SuffixLayout p) (hStore : StorageInvariant s)
    (hpc : s.pc=controlLabel k 1127 (by decide))
    (view : SuffixBuffer → Matrix (Fin p.n) (Fin p.n) ℂ) (hModel : SuffixMatrixModel p s.memory view)
    (nodes : List BlockNode) (hsum : (nodes.map BlockNode.order).sum=p.n)
    (hmarkers : ∀j,j<p.n → (realValue (s.memory (p.markers+j))=0 ↔ boundaryMarker nodes j=false))
    (hL : matrixMagnitudeSafe p.R (roundedMatrixMul b (view .adjoint) (view .schur)))
    (hRaw : matrixMagnitudeSafe p.R (roundedMatrixMul b
      (roundedMatrixMul b (view .adjoint) (view .schur)) (view .frame))) :
    ∃steps≤128*(p.n+1)^3,
      SuffixValueReturn k s (runFrom (levelProgram k) A tape s steps) b p (view .newBasis)
        (maskedValue nodes (roundedMatrixMul b (roundedMatrixMul b (view .adjoint) (view .schur)) (view .frame))) := by
  let TM:=24*p.n^3+13*p.n^2+4*p.n+10
  let l:=runFrom (levelProgram k) A tape s TM
  let L:=roundedMatrixMul b (view .adjoint) (view .schur)
  let vL:=Function.update view .left L
  have productL:=suffix_multiply_stage k .left A tape s b p ctx hpc (view .adjoint) (view .schur)
    (hModel .adjoint) (hModel .schur) (layout.disjoint .adjoint .left (by decide)) (layout.disjoint .schur .left (by decide))
  have lc : SuffixContext k l b p:=productL.2.1
  have lModel : SuffixMatrixModel p l.memory vL:=suffix_model_after_store p layout s.memory l.memory view .left L
    hModel productL.2.2.2.1 productL.2.2.2.2
  have lMarkers:=suffix_markers_interval_frame s.memory l.memory p p.left (layout.markers .left) productL.2.2.2.2
  obtain ⟨lgc,hlgc,lf,lctx,lpc,loutside⟩:=suffix_guard_stage k .left A tape l b p lc productL.2.2.1 L productL.2.2.2.1 (layout.scratch .left)
  let gl:=runFrom (levelProgram k) A tape l lgc
  have glp : gl.pc=controlLabel k 1141 (by decide):=by simpa only [L,hL,ite_true,suffixGuardNext] using lpc
  have glModel:=suffix_model_after_guard p layout l.memory gl.memory vL lModel loutside
  have glMarkers:=suffix_markers_after_guard p layout l.memory gl.memory loutside
  let raw:=roundedMatrixMul b L (view .frame)
  let r:=runFrom (levelProgram k) A tape gl TM
  let vR:=Function.update vL .raw raw
  have productR:=suffix_multiply_stage k .raw A tape gl b p lctx glp L (view .frame)
    (by simpa [vL,suffixBase,suffixMultiplyLeft,suffixMultiplyRight,Function.update_apply] using glModel .left)
    (by simpa [vL,suffixBase,suffixMultiplyLeft,suffixMultiplyRight,Function.update_apply] using glModel .frame)
    (layout.disjoint .left .raw (by decide)) (layout.disjoint .frame .raw (by decide))
  have rc : SuffixContext k r b p:=productR.2.1
  have rModel : SuffixMatrixModel p r.memory vR:=suffix_model_after_store p layout gl.memory r.memory vL .raw raw
    glModel productR.2.2.2.1 productR.2.2.2.2
  have rMarkers:=suffix_markers_interval_frame gl.memory r.memory p p.raw (layout.markers .raw) productR.2.2.2.2
  obtain ⟨rgc,hrgc,rf,rctx,rpc,routside⟩:=suffix_guard_stage k .raw A tape r b p rc productR.2.2.1 raw productR.2.2.2.1 (layout.scratch .raw)
  let gr:=runFrom (levelProgram k) A tape r rgc
  have grp : gr.pc=controlLabel k 1155 (by decide):=by simpa only [raw,L,hRaw,ite_true,suffixGuardNext] using rpc
  have grModel:=suffix_model_after_guard p layout r.memory gr.memory vR rModel routside
  have grMarkers:=suffix_markers_after_guard p layout r.memory gr.memory routside
  have grMarkerData : ∀j,j<p.n → (realValue (gr.memory (p.markers+j))=0 ↔ boundaryMarker nodes j=false):=by
    intro j hj
    have kept : gr.memory (p.markers+j)=s.memory (p.markers+j):=
      (grMarkers j hj).trans ((rMarkers j hj).trans ((glMarkers j hj).trans (lMarkers j hj)))
    rw [kept]
    exact hmarkers j hj
  let TK:=10*p.n*p.n+8*p.n+11
  let m:=runFrom (levelProgram k) A tape gr TK
  have mask:=suffix_mask_stage k A tape gr b p rctx grp
  have maskValue:=suffix_mask_stage_value k A tape gr b p rctx grp nodes hsum (layout.markers .raw) grMarkerData raw
    (by simpa [vR,suffixBase,Function.update_apply] using grModel .raw)
  have mModel:=suffix_model_after_store p layout gr.memory m.memory vR .raw (maskedValue nodes raw)
    grModel maskValue mask.2.2.2
  have mc : SuffixContext k m b p:=mask.2.1
  let out:=swapOutputsAfter k m
  have finish : runFrom (levelProgram k) A tape m 7=out:=swapOutputs_steps k A tape m mask.2.2.1 mc.status mc.zero mc.one mc.two
  have frame:=SuffixCallFrame.trans k s l m productL.1
    (SuffixCallFrame.trans k l gl m lf (SuffixCallFrame.trans k gl r m productR.1 (SuffixCallFrame.trans k r gr m rf mask.1)))
  have outside : ∀addr,SuffixOutside p addr → m.memory addr=s.memory addr:=by
    intro addr ha
    exact (mask.2.2.2 addr ha.raw).trans ((routside addr ha.scratch).trans ((productR.2.2.2.2 addr ha.raw).trans
      ((loutside addr ha.scratch).trans (productL.2.2.2.2 addr ha.left))))
  have execution : runFrom (levelProgram k) A tape s (TM+(lgc+(TM+(rgc+(TK+7)))))=out:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
    exact finish
  have total:=SuffixTotalReturn.prepend k s m out b p frame (suffix_success_return k m b p mc) outside
  have stored : StorageInvariant out:=by
    have result:=runFrom_storageInvariant _ A tape s hStore (TM+(lgc+(TM+(rgc+(TK+7)))))
    rwa [execution] at result
  refine ⟨TM+(lgc+(TM+(rgc+(TK+7)))),by dsimp [TM,TK];nlinarith,?_⟩
  rw [execution]
  refine ⟨total,?_,?_,?_,?_,?_,maskValue,?_,stored⟩
  · simpa [out,swapOutputsAfter,Function.update_apply,Fin.ext_iff,level_extraNaturals] using mc.flag
  · simp [out,swapOutputsAfter,mc.raw,Function.update_apply,Fin.ext_iff,level_extraNaturals]
  · simp [out,swapOutputsAfter,mc.schur,Function.update_apply,Fin.ext_iff,level_extraNaturals]
  · simp [out,swapOutputsAfter,mc.newBasis,Function.update_apply,Fin.ext_iff,level_extraNaturals]
  · simp [out,swapOutputsAfter,mc.basis,Function.update_apply,Fin.ext_iff,level_extraNaturals]
  · simpa [out,swapOutputsAfter,vR,vL,suffixBase,Function.update_apply] using mModel .newBasis

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
