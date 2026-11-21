module
public import Schur.BFSLevelSuffixValuePrefix
public import Schur.BFSLevelSuffixValueTail
public import Schur.BFSLevelSuffixTotal
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_entry_value {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (layout : SuffixLayout p) (hb : 2≤b) (hStore : StorageInvariant s)
    (hpc : s.pc=controlLabel k 1100 (by decide))
    (view : SuffixBuffer → Matrix (Fin p.n) (Fin p.n) ℂ) (hModel : SuffixMatrixModel p s.memory view)
    (nodes : List BlockNode) (hsum : (nodes.map BlockNode.order).sum=p.n)
    (hmarkers : ∀j,j<p.n → (realValue (s.memory (p.markers+j))=0 ↔ boundaryMarker nodes j=false))
    (hY : matrixMagnitudeSafe p.R (view .frame))
    (hQ : matrixMagnitudeSafe p.R (roundedMatrixMul b (view .basis) (view .frame)))
    (hL : matrixMagnitudeSafe p.R (roundedMatrixMul b (star (view .frame)) (view .schur)))
    (hRaw : matrixMagnitudeSafe p.R (roundedMatrixMul b
      (roundedMatrixMul b (star (view .frame)) (view .schur)) (view .frame))) :
    ∃steps≤512*(p.n+1)^3,
      SuffixValueReturn k s (runFrom (levelProgram k) A tape s steps) b p
        (roundedMatrixMul b (view .basis) (view .frame))
        (maskedValue nodes (roundedMatrixMul b (roundedMatrixMul b (star (view .frame)) (view .schur)) (view .frame))) := by
  obtain ⟨pcnt,hpcnt,frame,uctx,upc,umodel,ustore,umarkers,uoutside⟩:=
    suffix_value_prefix k A tape s b p ctx layout hb hStore hpc view hModel hY hQ
  let u:=runFrom (levelProgram k) A tape s pcnt
  have markers : ∀j,j<p.n → (realValue (u.memory (p.markers+j))=0 ↔ boundaryMarker nodes j=false):=by
    intro j hj
    rw [umarkers j hj]
    exact hmarkers j hj
  obtain ⟨tcnt,htcnt,result⟩:=suffix_value_tail k A tape u b p uctx layout ustore upc
    (suffixFirstView b view) umodel nodes hsum markers
    (by simpa [suffixFirstView,Function.update_apply] using hL)
    (by simpa [suffixFirstView,Function.update_apply] using hRaw)
  refine ⟨pcnt+tcnt,by nlinarith,?_⟩
  rw [Operational.runFrom_add]
  have complete:=SuffixValueReturn.prepend k s u _ b p _ _ frame result uoutside
  simpa [suffixFirstView,Function.update_apply] using complete

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
