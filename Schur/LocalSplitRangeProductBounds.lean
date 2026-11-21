module
public import Schur.LocalSplitAllPathsFrame
public import Schur.LocalSplitLateControlBounds
public import Schur.LocalSplitMatrixCallBounds
public import Schur.LocalSplitScanBoundedCall
public import Schur.LoopPrefixTools
public import Schur.LocalSplitLateFrame
public import Schur.LocalSplitMultiplyCall
public import Schur.LocalSplitFactorCall
public import Schur.LocalSplitScanCall
public import Schur.LocalSplitMemoryBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem range_product_scan_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hpc : s.pc=3782) (hflag : s.naturals 9=0)
    (P O : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hP : factorMemoryMatrix p.m s.memory p.work=P)
    (hO : factorMemoryMatrix p.m s.memory (rangeO p.work p.m)=O)
    (storage : StorageInvariant s)
    (M : ℕ) (res : SplitNaturalResources p M) (hNat : ∀r,s.naturals r ≤ M) :
    ∃cs≤12*p.m*p.m+5,
      let t:=runFrom splitProgram A tape s (6+((24*p.m^3+13*p.m^2+4*p.m+5)+(5+cs)))
      SplitCallFrame s t ∧ t.pc=3912 ∧ SplitThresholdContext t b p used ∧
      t.naturals 9=(if matrixMagnitudeSafe p.R (roundedMatrixMul b P O) then 0 else 1) ∧
      StorageInvariant t ∧
      factorMemoryMatrix p.m t.memory (rangeA p.work p.m)=roundedMatrixMul b P O ∧
      (∀r,t.naturals r ≤ M) ∧
      (∀u,u ≤ 6+((24*p.m^3+13*p.m^2+4*p.m+5)+(5+cs)) →
        ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) ∧
      ∀a,(a<p.work ∨ envelope p.work p.m≤a) → t.memory a=s.memory a := by
  let v:=runFrom splitProgram A tape s 6
  obtain ⟨cv,vpc,vmem,vbits,v0,v3,v4,v5⟩:=split_sample_scan_to_multiply A tape s b p used hpc h hflag
  have fv:=split_late_control_frame A tape s .sample hpc h.status h.zero hflag
  have bv:=split_late_control_natural_bounds A tape s .sample M hpc h.status h.zero hflag res.literals hNat
  have layout:=range_layout p.work p.m
  have sP : factorMemoryMatrix p.m v.memory p.work=P:=by rw [vmem];exact hP
  have sO : factorMemoryMatrix p.m v.memory (rangeO p.work p.m)=O:=by rw [vmem];exact hO
  let cm:=24*p.m^3+13*p.m^2+4*p.m+5
  let d:=runFrom splitProgram A tape v cm
  obtain ⟨fd,dpc,dvalue,dout⟩:=split_multiply_call A tape v b p.work (rangeO p.work p.m)
    (rangeA p.work p.m) P O vpc cv.status cv.precision v0 v3 v4 v5
    (by dsimp [rangeA];nlinarith) layout.2.1 sP sO
  have heap:=res.heap
  dsimp [envelope] at heap
  have rightEnd : rangeO p.work p.m+2*p.m*p.m ≤ M:=by dsimp [rangeO];nlinarith only [heap]
  have outEnd : rangeA p.work p.m+2*p.m*p.m ≤ M:=by dsimp [rangeA];nlinarith only [heap]
  have bd:=split_multiply_natural_bounds A tape v b p.work (rangeO p.work p.m) (rangeA p.work p.m) M
    vpc cv.status cv.precision v0 v3 v4 v5 res.two bv.1 rightEnd outEnd
  have cd:=split_threshold_context_call v d b p used cv fd
  let w:=runFrom splitProgram A tape d 5
  obtain ⟨cw,wpc,wmem,wbits,w3,w4,wlo,whi⟩:=split_multiply_to_scan_product A tape d b p used dpc cd
  have fw:=split_late_control_frame A tape d .multiply dpc cd.status cd.zero cd.zero
  have wvalue : factorMemoryMatrix p.m w.memory (rangeA p.work p.m)=roundedMatrixMul b P O:=by rw [wmem];exact dvalue
  have bw:=split_late_control_natural_bounds A tape d .multiply M dpc cd.status cd.zero cd.zero res.literals bd.1
  have scanEnd : rangeA p.work p.m+2*p.m*p.m+1 ≤ M:=by dsimp [rangeA];nlinarith only [heap]
  obtain ⟨cs,hcs,fg,gpc,gflag,gmem,gNat,gPrefix⟩:=split_scan_bounded_call A tape w .product (rangeA p.work p.m) p.R
    (roundedMatrixMul b P O) wpc cw.status w3 w4 wlo whi wvalue M bw.1 scanEnd
  let g:=runFrom splitProgram A tape w cs
  have cg:=split_threshold_context_call w g b p used cw fg
  have gvalue : factorMemoryMatrix p.m g.memory (rangeA p.work p.m)=roundedMatrixMul b P O:=by
    rw [gmem];exact wvalue
  have gLift : ∀u,u ≤ cs → ∀r,(runFrom splitProgram A tape w u).naturals r ≤ M^(2^64):=
    fun u hu r=>(gPrefix u hu r).trans (Nat.le_self_pow (by decide) M)
  have tailBound:=prefix_naturals_append A tape d w 5 cs (M^(2^64)) rfl bw.2 gLift
  have bodyBound:=prefix_naturals_append A tape v d cm (5+cs) (M^(2^64)) rfl bd.2 tailBound
  have fullBound:=prefix_naturals_append A tape s v 6 (cm+(5+cs)) (M^(2^64)) rfl bv.2 bodyBound
  have frame:=split_frame_trans s v g fv (split_frame_trans v d g fd (split_frame_trans d w g fw fg))
  have execution : runFrom splitProgram A tape s (6+(cm+(5+cs)))=g:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
  refine ⟨cs,hcs,?_⟩
  change let t:=runFrom splitProgram A tape s (6+(cm+(5+cs))); _
  rw [execution]
  refine ⟨frame,gpc,cg,gflag,?_,gvalue,gNat,?_,?_⟩
  · have st:=runFrom_storageInvariant _ A tape s storage (6+(cm+(5+cs)))
    rwa [execution] at st
  · exact fullBound
  · intro a ha
    have regions:=range_memory_outside p.work p.m a ha
    exact (congrFun gmem a).trans ((congrFun wmem a).trans ((dout a regions.1).trans (congrFun vmem a)))

end SchurFormal.LocalSplitVM
