module
public import Schur.LocalSplitAllPathsRank
public import Schur.LocalSplitProjectorBounds
public import Schur.LocalSplitScanBoundedCall
public import Schur.LocalSplitRankBoundedCall
public import Schur.LocalSplitRankControlBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false
/- The semantic phase proof follows the frozen all-path rank proof by the
rounding_proof agent. The additional fields prove sharp native resets and prefix caps. -/
theorem projector_rank_all_paths_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hb : 2 ≤ b) (hdecode : 2*p.m+1 < 2^b)
    (hpc : s.pc=2899) (hflag : s.naturals 108=0) (storage : StorageInvariant s)
    (M:ℕ) (res:SplitNaturalResources p M) (hNat:∀r,s.naturals r≤M) :
    ∃steps ≤ 60*p.m*p.m+18*p.m+98,
      let t:=runFrom splitProgram A tape s steps
      ((SplitLateReturn s t b p used ∧ t.naturals 134=1) ∨ SplitRankReady s t b p used) ∧
      (∀r,t.naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^64)) := by
  have room:=split_inverse_natural_room p.work p.m M res.heap
  let Y:=factorMemoryMatrix p.m s.memory p.work
  obtain ⟨cp,hcp,fp,ppc,pctx,pvalue,pstore,pout,d3,d4,dlo,dhi,pNat,pThrough⟩:=projector_stage_return_bounded
    A tape s b p used h hb hpc hflag Y rfl storage M res hNat
  let d:=runFrom splitProgram A tape s cp
  obtain ⟨cs,hcs,fs,spc,sflag,smem,sNat,sThrough⟩:=split_scan_bounded_call A tape d .projector p.work p.R
    (ComputedProjector.roundedProjector b Y) ppc pctx.status d3 d4 dlo dhi pvalue M pNat room.1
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
  have toW:runFrom splitProgram A tape s (cp+cs)=w:=Operational.runFrom_add A tape s cp cs
  have wThrough:=prefix_naturals_append A tape s d cp cs (M^(2^64)) rfl pThrough
    (fun k hk j=>(sThrough k hk j).trans (Nat.le_self_pow (by decide) M))
  by_cases scanOk : w.naturals 9=0
  · let g:=runFrom splitProgram A tape w 4
    obtain ⟨cg,gpc,gmem,gbits,g3,g4⟩:=split_projector_to_rank A tape w b p used spc cw scanOk
    have gNat:=split_projector_rank_natural_reset A tape w spc cw.status cw.zero scanOk M sNat
    have toG:runFrom splitProgram A tape s (cp+cs+4)=g:=by rw [Operational.runFrom_add,toW]
    have gThrough:=prefix_naturals_append A tape s w (cp+cs) 4 (M^(2^64)) toW wThrough
      (split_fixed_prefix A tape w M 4 res.literals sNat (by decide))
    let P:=factorMemoryMatrix p.m g.memory p.work
    obtain ⟨cr,hcr,fr,rpc,rvalue,rflag,rmem,rNat,rThrough⟩:=split_rank_bounded_call A tape g b p.work P hb hdecode
      gpc cg.status cg.precision g3 g4 rfl M res.two gNat room.1
      (by have rr:=res.heap;dsimp [envelope] at rr;nlinarith)
    let u:=runFrom splitProgram A tape g cr
    have cu:=split_threshold_context_call g u b p used cg fr
    have su : StorageInvariant u:=runFrom_storageInvariant _ A tape g
      (runFrom_storageInvariant _ A tape w sw 4) cr
    have toU:runFrom splitProgram A tape s (cp+cs+4+cr)=u:=by rw [Operational.runFrom_add,toG]
    have uThrough:=prefix_naturals_append A tape s g (cp+cs+4) cr (M^(2^64)) toG gThrough
      (fun k hk j=>(rThrough k hk j).trans (Nat.le_self_pow (by decide) M))
    by_cases rankOk : u.naturals 8=0
    · let r:=u.naturals 9
      have decoded : splitRankResult u=some r:=by simp [splitRankResult,rankOk,r]
      have hr : r ≤ p.m:=boundedRank_some_le p.m r _ (rvalue.symm.trans decoded)
      obtain ⟨ct,tpc,tmem,tbits,tr⟩:=split_rank_commit A tape u b p used rpc cu r rankOk rfl
      let t:=runFrom splitProgram A tape u 3
      have execution : runFrom splitProgram A tape s (cp+(cs+(4+(cr+3))))=t:=by
        rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
      have finalThrough:=prefix_naturals_append A tape s u (cp+cs+4+cr) 3 (M^(2^64)) toU uThrough
        (split_fixed_prefix A tape u M 3 res.literals rNat (by decide))
      refine ⟨cp+(cs+(4+(cr+3))),by nlinarith only [hcp,hcs,hcr],?_⟩
      rw [execution]
      refine ⟨Or.inr ⟨ct,tpc,by rw [tr];exact hr,tbits.trans (fr.bits.trans (gbits.trans fw.bits)),
        runFrom_storageInvariant _ A tape u su 3,?_⟩,
        split_rank_commit_natural_reset A tape u rpc cu.status cu.zero rankOk M rNat,
        by simpa only [Nat.add_assoc] using finalThrough⟩
      intro a ha
      exact (congrFun tmem a).trans ((congrFun rmem a).trans ((congrFun gmem a).trans (same a ha)))
    · have finish:=split_guard_rejected_steps A tape u .rank rpc cu.status cu.zero rankOk
      have result:=split_rejected_late_return A tape u .rank b p used cu su rpc rankOk
      have gu : SplitCallFrame w g:=split_projector_rank_control_frame A tape w spc cw.status cw.zero scanOk
      have fu:=split_frame_trans s w u fw (split_frame_trans w g u gu fr)
      refine ⟨cp+(cs+(4+(cr+3))),by nlinarith only [hcp,hcs,hcr],?_⟩
      rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,finish]
      refine ⟨Or.inl ⟨SplitLateReturn.prepend s u _ b p used fu result
        (fun a _ ha=>(congrFun rmem a).trans ((congrFun gmem a).trans (same a ha))),?_⟩,
        split_rejected_natural_reset u M (by have ht:=res.two;omega) rNat,?_⟩
      · simp [splitRejected]
      · have through:=prefix_naturals_append A tape s u (cp+cs+4+cr) 3 (M^(2^64)) toU uThrough
          (split_fixed_prefix A tape u M 3 res.literals rNat (by decide))
        simpa only [Nat.add_assoc] using through
  · have finish:=split_guard_rejected_steps A tape w .projector spc cw.status cw.zero scanOk
    have result:=split_rejected_late_return A tape w .projector b p used cw sw spc scanOk
    refine ⟨cp+(cs+3),by nlinarith only [hcp,hcs],?_⟩
    rw [Operational.runFrom_add,Operational.runFrom_add,finish]
    refine ⟨Or.inl ⟨SplitLateReturn.prepend s w _ b p used fw result (fun a _ ha=>same a ha),?_⟩,
      split_rejected_natural_reset w M (by have ht:=res.two;omega) sNat,?_⟩
    · simp [splitRejected]
    · have through:=prefix_naturals_append A tape s w (cp+cs) 3 (M^(2^64)) toW wThrough
        (split_fixed_prefix A tape w M 3 res.literals sNat (by decide))
      simpa only [Nat.add_assoc] using through

#print axioms projector_rank_all_paths_bounded
end SchurFormal.LocalSplitVM
