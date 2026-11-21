module
public import Schur.BFSSuffixNormalFirst
public import Schur.BFSSuffixNormalTail
public import Schur.BFSLevelSuffixKernel
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The literal zero exception flag forces all four guards to have succeeded.
No spectral or local numerical-success hypothesis is used. -/
theorem suffix_normal_value {inputOrder cap:ℕ}
    (k:LocalSplitKernel) (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState (levelProgram k)) (b:ℕ) (p:SuffixData) (total:ℕ)
    (ctx:SuffixContext k s b p) (layout:SuffixLayout p) (hb:2≤b) (storage:StorageInvariant s)
    (hpc:s.pc=controlLabel k 1100 (by decide))
    (hReturn:(runFrom (levelProgram k) A tape s total).pc=controlLabel k 1199 (by decide))
    (hStatus:(runFrom (levelProgram k) A tape s total).status=.running)
    (hSuccess:(runFrom (levelProgram k) A tape s total).naturals 23=0)
    (view:SuffixBuffer→Matrix (Fin p.n) (Fin p.n) ℂ) (hModel:SuffixMatrixModel p s.memory view)
    (nodes:List BlockNode) (hsum:(nodes.map BlockNode.order).sum=p.n)
    (hmarkers:∀ j,j < p.n → (realValue (s.memory (p.markers+j))=0 ↔ boundaryMarker nodes j=false)):
    SuffixValueReturn k s (runFrom (levelProgram k) A tape s total) b p
      (roundedMatrixMul b (view .basis) (view .frame))
      (maskedValue nodes (roundedMatrixMul b (roundedMatrixMul b (star (view .frame)) (view .schur)) (view .frame))):=by
  obtain ⟨hY,hQ⟩:=suffix_normal_first_guards k A tape s b p total ctx layout hpc hReturn hStatus hSuccess view hModel
  obtain ⟨pcnt,hpcnt,frame,uctx,upc,umodel,ustore,umarkers,uoutside⟩:=
    suffix_value_prefix k A tape s b p ctx layout hb storage hpc view hModel hY hQ
  let u:=runFrom (levelProgram k) A tape s pcnt
  have tail:=suffix_normal_tail_guards k A tape s u b p pcnt total rfl uctx layout upc
    hReturn hStatus hSuccess (suffixFirstView b view) umodel
  have hL:matrixMagnitudeSafe p.R (roundedMatrixMul b (star (view .frame)) (view .schur)):=by
    simpa [suffixFirstView,Function.update_apply] using tail.1
  have hRaw:matrixMagnitudeSafe p.R
      (roundedMatrixMul b (roundedMatrixMul b (star (view .frame)) (view .schur)) (view .frame)):=by
    simpa [suffixFirstView,Function.update_apply] using tail.2
  obtain ⟨chosen,hChosen,value⟩:=suffix_entry_value k A tape s b p ctx layout hb storage hpc view hModel
    nodes hsum hmarkers hY hQ hL hRaw
  have clock:=active_return_time_unique A tape s (controlLabel k 1199 (by decide)) 30
    (level_code_1199 k) chosen total value.pc value.status hReturn hStatus
  simpa only [clock] using value

end SchurFormal.BFSLevelVM
