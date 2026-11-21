module
public import Schur.LocalSplitRankStage
public import Schur.LocalSplitSamplerPrepare
public import Schur.LocalSplitRandomFrame
public import Schur.LocalRankStages
public import Schur.SamplerMatrixDescriptor
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SubdivisionValue QRFactorVM LocalSplitWorkspace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

theorem split_sampler_descriptor_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hpc : s.pc=3200) (h : SplitThresholdContext s b p used)
    (hCount : s.naturals 6=p.m*r) (hUsed : s.naturals 8=used) (hCap : s.naturals 9=p.cap)
    (hRows : s.naturals 18=p.m) (hCols : s.naturals 19=r) (hRank : s.naturals 132=r)
    (hFit : used+p.m*r≤p.cap) :
    let t:=runFrom splitProgram A tape s 7
    SplitThresholdContext t b p used ∧ t.pc=3219 ∧ t.usedBits=s.usedBits ∧ t.memory=s.memory ∧
      t.naturals 18=p.m ∧ t.naturals 19=r ∧ t.naturals 132=r ∧
      t.naturals 16=used+p.m*r ∧ t.naturals 16≤t.naturals 9 := by
  let e:=samplerEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  have srcStatus:src.status=.running:=h.status
  have fit : src.naturals 8+src.naturals 6≤src.naturals 9 := by
    change s.naturals 8+s.naturals 6≤s.naturals 9
    rw [hUsed,hCount,hCap]
    exact hFit
  have no : ¬src.naturals 9<src.naturals 8+src.naturals 6:=by omega
  have source : runFrom SamplerMatrixVM.matrixProgram A tape src 7=
      {SamplerMatrixVM.initialized src with pc:=19} := by
    change runFrom SamplerMatrixVM.matrixProgram A tape src (6+1)=_
    rw [runFrom_add,SamplerMatrixVM.initialize_steps A tape src rfl h.status]
    simp [runFrom,transition,SamplerMatrixVM.initialized,srcStatus,no]
  have sourceStatus : (runFrom SamplerMatrixVM.matrixProgram A tape src 7).status=.running := by
    rw [source];exact h.status
  have avoid:=runFrom_prefix_avoids_halt A tape src 7 sourceStatus 449 0 SamplerMatrixVM.matrix_program_return
  have relation:=projectState_relation e.toRegisterEmbedding 0 s hpc
  have lift:=runFrom_subroutine e A tape src s relation 7 (fun i hi _=>avoid i hi)
  have frame : SplitCallFrame s (runFrom splitProgram A tape s 7) := by
    refine ⟨lift.2.2.2.2.2.2.trans sourceStatus,?_,?_,?_,?_⟩
    · rw [lift.2.2.2.2.1,source];rfl
    · rw [lift.2.2.2.2.2.1,source];rfl
    · intro r hr
      apply subroutine_natural_frame e A tape src s relation 7 (fun i hi=>avoid i hi) r
      intro i heq
      have hv:=congrArg Fin.val heq
      rw [sampler_embedding_naturals] at hv
      have hi:i.val<64:=i.isLt
      omega
    · intro r hr
      apply subroutine_real_frame e A tape src s relation 7 (fun i hi=>avoid i hi) r
      intro i heq
      have hv:=congrArg Fin.val heq
      rw [sampler_embedding_reals] at hv
      have hi:i.val<32:=i.isLt
      omega
  have ctx:=split_threshold_context_call s _ b p used h frame
  have natural (i : Fin 64) : (runFrom splitProgram A tape s 7).naturals (e.naturals i)=
      (SamplerMatrixVM.initialized src).naturals i := by rw [lift.2.2.1 i,source]
  have nRows : (SamplerMatrixVM.initialized src).naturals 18=p.m := by
    simpa [SamplerMatrixVM.initialized,Function.update_apply,Fin.ext_iff] using
      (show src.naturals 18=p.m from hRows)
  have nCols : (SamplerMatrixVM.initialized src).naturals 19=r := by
    simpa [SamplerMatrixVM.initialized,Function.update_apply,Fin.ext_iff] using
      (show src.naturals 19=r from hCols)
  have endValue : (runFrom splitProgram A tape s 7).naturals 16=used+p.m*r := by
    have value:=natural 16
    have exactEnd : (SamplerMatrixVM.initialized src).naturals 16=used+p.m*r := by
      change s.naturals 8+s.naturals 6=used+p.m*r
      rw [hUsed,hCount]
    exact value.trans exactEnd
  have capValue : (runFrom splitProgram A tape s 7).naturals 9=p.cap := by
    apply (natural 9).trans
    simpa [SamplerMatrixVM.initialized,Function.update_apply,Fin.ext_iff] using
      (show src.naturals 9=p.cap from hCap)
  dsimp only
  refine ⟨ctx,?_,frame.bits,?_,?_,?_,?_,?_,?_⟩
  · rw [lift.1,source];rfl
  · rw [lift.2.2.2.1,source];rfl
  · exact (natural 18).trans nRows
  · exact (natural 19).trans nCols
  · exact (frame.naturals 132 (by decide)).trans hRank
  · exact endValue
  · rw [endValue,capValue];exact hFit

theorem split_probe_request_prefix {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (C : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hdecode : 2*p.m+1<2^b) (hpc : s.pc=0) (h : SplitInputs s b p used)
    (storage : StorageInvariant s) (hC : factorMemoryMatrix p.m s.memory p.input=C)
    (hsep : p.input+2*p.m*p.m≤p.work)
    (probe : localRankValue b p.count p.R p.horizontal p.cut C=some r)
    (hzero : r≠0) (hfull : r≠p.m) (hFit : used+p.m*r≤p.cap) :
    ∃steps≤p.count*(16384*(p.m+1)^3)+91*p.m*p.m+22*p.m+201,
      let t:=runFrom splitProgram A tape s steps
      SplitThresholdContext t b p used ∧ t.pc=3219 ∧ t.usedBits=s.usedBits ∧
      t.naturals 18=p.m ∧ t.naturals 19=r ∧ t.naturals 132=r ∧
      t.naturals 16=used+p.m*r ∧ t.naturals 16≤t.naturals 9 ∧
      factorMemoryMatrix p.m t.memory p.input=C := by
  obtain ⟨Y,Pt,hY,hPt,hRank,hr⟩:=localRankValue_stages b p.count p.R p.horizontal p.cut C r probe
  have projector:=CheckedNewtonVM.guardedMatrix_some_info p.R (ComputedProjector.roundedProjector b Y) Pt hPt
  have rankSource : TraceRank.traceRank b p.m
      (RoundedSum.roundedTrace b (ComputedProjector.roundedProjector b Y))=some r := by
    rw [←projector.2];exact hRank
  obtain ⟨cn,hcn,ctx,npc,nr,_,nb,_,nout⟩:=split_rank_stage_return A tape s b p used r C Y
    hb hm hsmall hr hdecode hpc h storage hC hsep hY projector.1 rankSource
  let q:=runFrom splitProgram A tape s cn
  let v:MachineState splitProgram:={q with pc:=130}
  have branch:=split_nontrivial_rank_steps A tape q b p used r npc ctx nr hzero hfull
  have vf : SplitCallFrame q v:=⟨ctx.status,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have vc:=split_threshold_context_call q v b p used ctx vf
  obtain ⟨dc,dpc,dm,db,_,_,_,dcount,_,du,dcap,drows,dcols,dr,_,_,_⟩:=
    split_sampler_prepare A tape v b p used r rfl vc nr
  let d:=runFrom splitProgram A tape v 12
  obtain ⟨tc,tpc,tb,tm,trows,tcols,tr,tend,tfit⟩:=
    split_sampler_descriptor_return A tape d b p used r dpc dc dcount du dcap drows dcols dr hFit
  refine ⟨cn+(2+(12+7)),by omega,?_⟩
  rw [runFrom_add,runFrom_add,branch,runFrom_add]
  refine ⟨tc,tpc,tb.trans (db.trans nb),trows,tcols,tr,tend,tfit,?_⟩
  rw [tm,dm]
  apply (projector_memory_matrix_before (m:=p.m) s.memory q.memory p.input p.work hsep
    (fun a ha=>nout a (Or.inl ha))).trans hC

#print axioms split_sampler_descriptor_return
#print axioms split_probe_request_prefix
end SchurFormal.LocalSplitVM
