module
public import Schur.LocalSplitAllPathsFrame
public import Schur.LocalSplitProjectorReady
public import Schur.LocalSplitRankControl
public import Schur.LocalSplitRankCall
public import Schur.LocalSplitScanCall
public import Schur.LocalSplitMemoryBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem split_projector_rank_control_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (hpc : s.pc=3092) (hs : s.status=.running)
    (hz : s.naturals 157=0) (hf : s.naturals 9=0) :
    SplitCallFrame s (runFrom splitProgram A tape s 4) := by
  constructor
  all_goals try simp [runFrom,transition,hpc,hs,hz,hf,scanP_return]
  all_goals
    intro r hr
    have hr64 : 64 ≤ r.val:=by omega
    simp [runFrom,transition,hpc,hs,hz,hf,scanP_return,naturalOperation,Function.update_apply]
    split_ifs <;> first
      | rfl
      | (simp_all only [Fin.ext_iff]; norm_num [splitProgram,linkedProgram,splitShape] at * <;> omega)

theorem boundedRank_some_le (m r : ℕ) (v : Option ℕ)
    (h : TraceRankControllerVM.boundedRank m v=some r) : r ≤ m := by
  cases v with
  | none => simp [TraceRankControllerVM.boundedRank] at h
  | some k =>
    by_cases hk : k ≤ m
    · have eq : k=r:=by simpa [TraceRankControllerVM.boundedRank,hk] using h
      simpa [←eq] using hk
    · simp [TraceRankControllerVM.boundedRank,hk] at h

structure SplitRankReady (initial current : MachineState splitProgram)
    (b : ℕ) (p : SplitData) (used : ℕ) : Prop where
  context : SplitThresholdContext current b p used
  pc : current.pc=122
  rank : current.naturals 132 ≤ p.m
  bits : current.usedBits=initial.usedBits
  storage : StorageInvariant current
  memory : ∀a,(a < p.work ∨ envelope p.work p.m ≤ a) → current.memory a=initial.memory a

theorem projector_rank_all_paths {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hb : 2 ≤ b) (hdecode : 2*p.m+1 < 2^b)
    (hpc : s.pc=2899) (hflag : s.naturals 108=0) (storage : StorageInvariant s) :
    ∃steps ≤ 60*p.m*p.m+18*p.m+98,
      let t:=runFrom splitProgram A tape s steps
      (SplitLateReturn s t b p used ∧ t.naturals 134=1) ∨ SplitRankReady s t b p used := by
  let Y:=factorMemoryMatrix p.m s.memory p.work
  obtain ⟨cp,hcp,fp,ppc,pctx,pvalue,pstore,pout,d3,d4,dlo,dhi⟩:=projector_stage_return_ready
    A tape s b p used h hb hpc hflag Y rfl storage
  let d:=runFrom splitProgram A tape s cp
  obtain ⟨cs,hcs,fs,spc,sflag,smem⟩:=split_scan_call A tape d .projector p.work p.R
    (ComputedProjector.roundedProjector b Y) ppc pctx.status d3 d4 dlo dhi pvalue
  let w:=runFrom splitProgram A tape d cs
  have cw:=split_threshold_context_call d w b p used pctx fs
  have sw : StorageInvariant w:=runFrom_storageInvariant _ A tape d pstore cs
  have fw:=split_frame_trans s d w fp fs
  have same (a : ℕ) (ha : a < p.work ∨ envelope p.work p.m ≤ a) : w.memory a=s.memory a:=by
    have hproj : a < p.work ∨ p.work+4*p.m*p.m ≤ a:=by
      rcases ha with ha|ha
      · exact Or.inl ha
      · right;dsimp [envelope] at ha;nlinarith only [ha]
    exact (congrFun smem a).trans (pout a hproj)
  by_cases scanOk : w.naturals 9=0
  · let g:=runFrom splitProgram A tape w 4
    obtain ⟨cg,gpc,gmem,gbits,g3,g4⟩:=split_projector_to_rank A tape w b p used spc cw scanOk
    let P:=factorMemoryMatrix p.m g.memory p.work
    obtain ⟨cr,hcr,fr,rpc,rvalue,rflag,rmem⟩:=split_rank_call A tape g b p.work P hb hdecode
      gpc cg.status cg.precision g3 g4 rfl
    let u:=runFrom splitProgram A tape g cr
    have cu:=split_threshold_context_call g u b p used cg fr
    have su : StorageInvariant u:=runFrom_storageInvariant _ A tape g
      (runFrom_storageInvariant _ A tape w sw 4) cr
    by_cases rankOk : u.naturals 8=0
    · let r:=u.naturals 9
      have decoded : splitRankResult u=some r:=by simp [splitRankResult,rankOk,r]
      have hr : r ≤ p.m:=boundedRank_some_le p.m r _ (rvalue.symm.trans decoded)
      obtain ⟨ct,tpc,tmem,tbits,tr⟩:=split_rank_commit A tape u b p used rpc cu r rankOk rfl
      let t:=runFrom splitProgram A tape u 3
      have execution : runFrom splitProgram A tape s (cp+(cs+(4+(cr+3))))=t:=by
        rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
      refine ⟨cp+(cs+(4+(cr+3))),by nlinarith only [hcp,hcs,hcr],?_⟩
      rw [execution]
      refine Or.inr ⟨ct,tpc,by rw [tr];exact hr,tbits.trans (fr.bits.trans (gbits.trans fw.bits)),
        runFrom_storageInvariant _ A tape u su 3,?_⟩
      intro a ha
      exact (congrFun tmem a).trans ((congrFun rmem a).trans ((congrFun gmem a).trans (same a ha)))
    · have finish:=split_guard_rejected_steps A tape u .rank rpc cu.status cu.zero rankOk
      have result:=split_rejected_late_return A tape u .rank b p used cu su rpc rankOk
      have gu : SplitCallFrame w g:=split_projector_rank_control_frame A tape w spc cw.status cw.zero scanOk
      have fu:=split_frame_trans s w u fw (split_frame_trans w g u gu fr)
      refine ⟨cp+(cs+(4+(cr+3))),by nlinarith only [hcp,hcs,hcr],?_⟩
      rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,finish]
      refine Or.inl ⟨SplitLateReturn.prepend s u _ b p used fu result
        (fun a _ ha=>(congrFun rmem a).trans ((congrFun gmem a).trans (same a ha))),?_⟩
      simp [splitRejected]
  · have finish:=split_guard_rejected_steps A tape w .projector spc cw.status cw.zero scanOk
    have result:=split_rejected_late_return A tape w .projector b p used cw sw spc scanOk
    refine ⟨cp+(cs+3),by nlinarith only [hcp,hcs],?_⟩
    rw [Operational.runFrom_add,Operational.runFrom_add,finish]
    refine Or.inl ⟨SplitLateReturn.prepend s w _ b p used fw result (fun a _ ha=>same a ha),?_⟩
    simp [splitRejected]

end SchurFormal.LocalSplitVM
