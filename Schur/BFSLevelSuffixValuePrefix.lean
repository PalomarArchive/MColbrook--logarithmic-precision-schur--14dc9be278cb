module
public import Schur.BFSLevelSuffixValueModel
public import Schur.BFSLevelSuffixMultiplyStage
public import Schur.BFSLevelSuffixFinalStages
public import Schur.BFSLevelSuffixTotalFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] noncomputable def suffixFirstView (b : ℕ) {p : SuffixData}
    (view : SuffixBuffer → Matrix (Fin p.n) (Fin p.n) ℂ) :=
  Function.update (Function.update view .newBasis (roundedMatrixMul b (view .basis) (view .frame)))
    .adjoint (star (view .frame))

theorem suffix_value_prefix {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (layout : SuffixLayout p) (hb : 2≤b) (hStore : StorageInvariant s)
    (hpc : s.pc=controlLabel k 1100 (by decide))
    (view : SuffixBuffer → Matrix (Fin p.n) (Fin p.n) ℂ) (hModel : SuffixMatrixModel p s.memory view)
    (hY : matrixMagnitudeSafe p.R (view .frame))
    (hQ : matrixMagnitudeSafe p.R (roundedMatrixMul b (view .basis) (view .frame))) :
    ∃steps≤128*(p.n+1)^3,
      let result:=runFrom (levelProgram k) A tape s steps
      SuffixCallFrame k s result ∧ SuffixContext k result b p ∧ result.pc=controlLabel k 1127 (by decide) ∧
      SuffixMatrixModel p result.memory (suffixFirstView b view) ∧ StorageInvariant result ∧
      (∀j,j<p.n → result.memory (p.markers+j)=s.memory (p.markers+j)) ∧
      ∀addr,SuffixOutside p addr → result.memory addr=s.memory addr := by
  obtain ⟨yc,hyc,yf,yctx,ypc,youtside⟩:=suffix_guard_stage k .frame A tape s b p ctx hpc (view .frame) (hModel .frame) (layout.scratch .frame)
  let y:=runFrom (levelProgram k) A tape s yc
  have yp : y.pc=controlLabel k 1110 (by decide):=by simpa only [hY,ite_true,suffixGuardNext] using ypc
  have yModel:=suffix_model_after_guard p layout s.memory y.memory view hModel youtside
  have yMarkers:=suffix_markers_after_guard p layout s.memory y.memory youtside
  let TM:=24*p.n^3+13*p.n^2+4*p.n+10
  let m:=runFrom (levelProgram k) A tape y TM
  have product:=suffix_multiply_stage k .basis A tape y b p yctx yp (view .basis) (view .frame)
    (yModel .basis) (yModel .frame) (layout.disjoint .basis .newBasis (by decide)) (layout.disjoint .frame .newBasis (by decide))
  have mctx : SuffixContext k m b p:=product.2.1
  let Q:=roundedMatrixMul b (view .basis) (view .frame)
  let v1:=Function.update view .newBasis Q
  have mModel : SuffixMatrixModel p m.memory v1:=suffix_model_after_store p layout y.memory m.memory view .newBasis Q
    yModel product.2.2.2.1 product.2.2.2.2
  have mMarkers:=suffix_markers_interval_frame y.memory m.memory p p.newBasis (layout.markers .newBasis) product.2.2.2.2
  obtain ⟨qc,hqc,qf,qctx,qpc,qoutside⟩:=suffix_guard_stage k .basis A tape m b p mctx product.2.2.1 Q product.2.2.2.1 (layout.scratch .newBasis)
  let q:=runFrom (levelProgram k) A tape m qc
  have qp : q.pc=controlLabel k 1124 (by decide):=by simpa only [Q,hQ,ite_true,suffixGuardNext] using qpc
  have qModel:=suffix_model_after_guard p layout m.memory q.memory v1 mModel qoutside
  have qMarkers:=suffix_markers_after_guard p layout m.memory q.memory qoutside
  let TA:=17*p.n*p.n+10
  let a:=runFrom (levelProgram k) A tape q TA
  have qStorage : StorageInvariant q:=runFrom_storageInvariant _ A tape m
    (runFrom_storageInvariant _ A tape y (runFrom_storageInvariant _ A tape s hStore yc) TM) qc
  have adj:=suffix_adjoint_stage k A tape q b p qctx qp hb qStorage layout.adjoint (view .frame)
    (by simpa [v1,suffixBase,Function.update_apply] using qModel .frame)
  have aModel : SuffixMatrixModel p a.memory (suffixFirstView b view):=
    suffix_model_after_store p layout q.memory a.memory v1 .adjoint (star (view .frame)) qModel adj.2.2.2.1 adj.2.2.2.2
  have aMarkers:=suffix_markers_interval_frame q.memory a.memory p p.adjoint (layout.markers .adjoint) adj.2.2.2.2
  have frame:=SuffixCallFrame.trans k s y a yf (SuffixCallFrame.trans k y m a product.1 (SuffixCallFrame.trans k m q a qf adj.1))
  have execution : runFrom (levelProgram k) A tape s (yc+(TM+(qc+TA)))=a:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
  refine ⟨yc+(TM+(qc+TA)),by dsimp [TM,TA];nlinarith,?_⟩
  rw [execution]
  refine ⟨frame,adj.2.1,adj.2.2.1,aModel,runFrom_storageInvariant _ A tape q qStorage TA,?_,?_⟩
  · intro j hj
    exact (aMarkers j hj).trans ((qMarkers j hj).trans ((mMarkers j hj).trans (yMarkers j hj)))
  · intro addr ha
    exact (adj.2.2.2.2 addr ha.adjoint).trans ((qoutside addr ha.scratch).trans
      ((product.2.2.2.2 addr ha.basis).trans (youtside addr ha.scratch)))

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
