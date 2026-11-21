module
public import Schur.LocalSplitRangeProductBounds
public import Schur.LocalSplitFactorBoundedCall
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem range_factor_stage_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hb : 2 ≤ b) (hm : 1 ≤ p.m)
    (hsmall : (p.m:ℝ)*roundingUnit b ≤ 1/128)
    (hpc : s.pc=3782) (hflag : s.naturals 9=0)
    (P O : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hP : factorMemoryMatrix p.m s.memory p.work=P)
    (hO : factorMemoryMatrix p.m s.memory (rangeO p.work p.m)=O)
    (hSafe : matrixMagnitudeSafe p.R (roundedMatrixMul b P O)) (storage : StorageInvariant s)
    (M : ℕ) (res : SplitNaturalResources p M) (hNat : ∀r,s.naturals r ≤ M) :
    ∃steps ≤ 8192*(p.m+1)^3,
      let t:=runFrom splitProgram A tape s steps
      SplitCallFrame s t ∧ t.pc=5500 ∧ t.naturals 63=0 ∧ SplitThresholdContext t b p used ∧ StorageInvariant t ∧
      factorMemoryMatrix p.m t.memory (rangeR p.work p.m)=qrHouseholderR b (roundedMatrixMul b P O) ∧
      factorMemoryMatrix p.m t.memory (rangeU p.work p.m)=(qrHouseholderStates b (roundedMatrixMul b P O) p.m).2 ∧
      (∀a,(a < p.work ∨ envelope p.work p.m ≤ a) → t.memory a=s.memory a) ∧
      (∀r,t.naturals r ≤ M) ∧
      (∀u,u ≤ steps → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  obtain ⟨cs,hcs,fg,gpc,cg,gflag,sg,gvalue,gNat,gPrefix,goutside⟩:=range_product_scan_bounded A tape s b p used
    h hpc hflag P O hP hO storage M res hNat
  let clock:=6+((24*p.m^3+13*p.m^2+4*p.m+5)+(5+cs))
  let g:=runFrom splitProgram A tape s clock
  have currentFlag : g.naturals 9=(if matrixMagnitudeSafe p.R (roundedMatrixMul b P O) then 0 else 1):=gflag
  have gzero : g.naturals 9=0:=by rw [currentFlag,if_pos hSafe]
  let f:=runFrom splitProgram A tape g 8
  obtain ⟨cf,fpc,fmem,_,f48,f49,f50,f51,f52⟩:=split_product_scan_to_factor A tape g b p used gpc cg gzero
  have ff:=split_late_control_frame A tape g .product gpc cg.status cg.zero gzero
  have bf:=split_late_control_natural_bounds A tape g .product M gpc cg.status cg.zero gzero res.literals gNat
  have fvalue : factorMemoryMatrix p.m f.memory (rangeA p.work p.m)=roundedMatrixMul b P O:=by rw [fmem];exact gvalue
  have sf : StorageInvariant f:=runFrom_storageInvariant _ A tape g sg 8
  obtain ⟨cq,hcq,fq,qpc,qflag,sq,qNat,qPrefix,qR,qU,qoutside⟩:=split_factor_bounded_call A tape f b p
    (roundedMatrixMul b P O) hb hm hsmall fpc cf.status cf.precision f48 f49 f50 f51 f52 fvalue sf M res bf.1
  let q:=runFrom splitProgram A tape f cq
  have frame:=split_frame_trans s g q fg (split_frame_trans g f q ff fq)
  have execution : runFrom splitProgram A tape s (clock+(8+cq))=q:=by
    rw [Operational.runFrom_add,Operational.runFrom_add]
  have body:=prefix_naturals_append A tape g f 8 cq (M^(2^64)) rfl bf.2 qPrefix
  have full:=prefix_naturals_append A tape s g clock (8+cq) (M^(2^64)) rfl gPrefix body
  refine ⟨clock+(8+cq),by dsimp [clock];nlinarith only [hcs,hcq,hm],?_⟩
  rw [execution]
  refine ⟨frame,qpc,qflag,split_threshold_context_call s q b p used h frame,sq,qR,qU,?_,qNat,?_⟩
  · intro a ha
    have regions:=range_memory_outside p.work p.m a ha
    exact (qoutside a regions.2.1 regions.2.2.1 regions.2.2.2).trans ((congrFun fmem a).trans (goutside a ha))
  · exact full

end SchurFormal.LocalSplitVM
