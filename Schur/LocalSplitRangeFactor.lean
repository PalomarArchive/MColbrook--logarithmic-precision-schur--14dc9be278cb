module
public import Schur.LocalSplitLateControl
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

theorem range_factor_stage_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hb : 2≤b) (hm : 1≤p.m)
    (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=3782) (hflag : s.naturals 9=0)
    (P O : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hP : factorMemoryMatrix p.m s.memory p.work=P)
    (hO : factorMemoryMatrix p.m s.memory (rangeO p.work p.m)=O)
    (hSafe : matrixMagnitudeSafe p.R (roundedMatrixMul b P O))
    (storage : StorageInvariant s) :
    ∃steps≤8192*(p.m+1)^3,
      let t:=runFrom splitProgram A tape s steps
      SplitCallFrame s t ∧ t.pc=5500 ∧ t.naturals 63=0 ∧
      SplitThresholdContext t b p used ∧ StorageInvariant t ∧
      factorMemoryMatrix p.m t.memory (rangeR p.work p.m)=qrHouseholderR b (roundedMatrixMul b P O) ∧
      factorMemoryMatrix p.m t.memory (rangeU p.work p.m)=(qrHouseholderStates b (roundedMatrixMul b P O) p.m).2 ∧
      ∀a,(a<p.work ∨ envelope p.work p.m≤a)→t.memory a=s.memory a := by
  let v:=runFrom splitProgram A tape s 6
  obtain ⟨cv,vpc,vmem,vbits,v0,v3,v4,v5⟩:=split_sample_scan_to_multiply A tape s b p used hpc h hflag
  have fv:=split_late_control_frame A tape s .sample hpc h.status h.zero hflag
  have layout:=range_layout p.work p.m
  have sP : factorMemoryMatrix p.m v.memory p.work=P:=by rw [vmem];exact hP
  have sO : factorMemoryMatrix p.m v.memory (rangeO p.work p.m)=O:=by rw [vmem];exact hO
  let cm:=24*p.m^3+13*p.m^2+4*p.m+5
  let d:=runFrom splitProgram A tape v cm
  obtain ⟨fd,dpc,dvalue,dout⟩:=split_multiply_call A tape v b p.work (rangeO p.work p.m)
    (rangeA p.work p.m) P O vpc cv.status cv.precision v0 v3 v4 v5
    (by dsimp [rangeA];nlinarith) layout.2.1 sP sO
  have cd:=split_threshold_context_call v d b p used cv fd
  let w:=runFrom splitProgram A tape d 5
  obtain ⟨cw,wpc,wmem,wbits,w3,w4,wlo,whi⟩:=split_multiply_to_scan_product A tape d b p used dpc cd
  have fw:=split_late_control_frame A tape d .multiply dpc cd.status cd.zero cd.zero
  have wvalue : factorMemoryMatrix p.m w.memory (rangeA p.work p.m)=roundedMatrixMul b P O:=by rw [wmem];exact dvalue
  obtain ⟨cs,hcs,fg,gpc,gflag,gmem⟩:=split_scan_call A tape w .product (rangeA p.work p.m) p.R
    (roundedMatrixMul b P O) wpc cw.status w3 w4 wlo whi wvalue
  let g:=runFrom splitProgram A tape w cs
  have cg:=split_threshold_context_call w g b p used cw fg
  have gzero : g.naturals 9=0:=by simpa only [if_pos hSafe] using gflag
  let f:=runFrom splitProgram A tape g 8
  obtain ⟨cf,fpc,fmem,fbits,f48,f49,f50,f51,f52⟩:=split_product_scan_to_factor A tape g b p used gpc cg gzero
  have ff:=split_late_control_frame A tape g .product gpc cg.status cg.zero gzero
  have fvalue : factorMemoryMatrix p.m f.memory (rangeA p.work p.m)=roundedMatrixMul b P O:=by rw [fmem,gmem];exact wvalue
  have stf : StorageInvariant f:=runFrom_storageInvariant _ A tape g
    (runFrom_storageInvariant _ A tape w (runFrom_storageInvariant _ A tape d
      (runFrom_storageInvariant _ A tape v (runFrom_storageInvariant _ A tape s storage _) _) _) _) _
  obtain ⟨cq,hcq,fq,qpc,qflag,stq,qR,qU,qout⟩:=split_factor_call A tape f b p
    (roundedMatrixMul b P O) hb hm hsmall fpc cf.status cf.precision f48 f49 f50 f51 f52 fvalue stf
  let q:=runFrom splitProgram A tape f cq
  have frame:=split_frame_trans s v q fv (split_frame_trans v d q fd (split_frame_trans d w q fw
    (split_frame_trans w g q fg (split_frame_trans g f q ff fq))))
  have execution : runFrom splitProgram A tape s (6+(cm+(5+(cs+(8+cq)))))=q:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
  refine ⟨6+(cm+(5+(cs+(8+cq)))),by dsimp [cm];nlinarith,?_⟩
  rw [execution]
  refine ⟨frame,qpc,qflag,split_threshold_context_call s q b p used h frame,stq,qR,qU,?_⟩
  intro a ha
  have regions:=range_memory_outside p.work p.m a ha
  exact (qout a regions.2.1 regions.2.2.1 regions.2.2.2).trans
    ((congrFun fmem a).trans ((congrFun gmem a).trans ((congrFun wmem a).trans
      ((dout a regions.1).trans (congrFun vmem a)))))

#print axioms range_factor_stage_return
end SchurFormal.LocalSplitVM
