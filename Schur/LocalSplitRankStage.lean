module
public import Schur.LocalSplitNewtonStage
public import Schur.LocalSplitProjectorReady
public import Schur.LocalSplitScanCall
public import Schur.LocalSplitRankCall
public import Schur.LocalSplitRankControl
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

theorem split_rank_stage_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (C Y : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hr : r≤p.m) (hdecode : 2*p.m+1<2^b)
    (hpc : s.pc=0) (h : SplitInputs s b p used) (storage : StorageInvariant s)
    (hC : factorMemoryMatrix p.m s.memory p.input=C) (hsep : p.input+2*p.m*p.m≤p.work)
    (horbit : ActualSignIteration.checkedNewtonOrbit b p.R
      (roundedInitialShift b p.horizontal C p.cut) p.count=some Y)
    (hSafe : matrixMagnitudeSafe p.R (ComputedProjector.roundedProjector b Y))
    (hRank : TraceRank.traceRank b p.m
      (RoundedSum.roundedTrace b (ComputedProjector.roundedProjector b Y))=some r) :
    ∃steps≤p.count*(16384*(p.m+1)^3)+91*p.m*p.m+22*p.m+180,
      let t:=runFrom splitProgram A tape s steps
      SplitThresholdContext t b p used ∧ t.pc=122 ∧ t.naturals 132=r ∧
      factorMemoryMatrix p.m t.memory p.work=ComputedProjector.roundedProjector b Y ∧
      t.usedBits=s.usedBits ∧ StorageInvariant t ∧
      ∀a,(a<p.work ∨ envelope p.work p.m≤a)→t.memory a=s.memory a := by
  obtain ⟨cn,hcn,cnctx,npc,nflag,nvalue,nbits,nstore,nout⟩:=split_newton_stage_return
    A tape s b p used C Y hb hm hsmall hpc h storage hC hsep horbit
  let v:=runFrom splitProgram A tape s cn
  obtain ⟨cp,hcp,fp,ppc,pctx,pvalue,pstore,pout,d3,d4,dlo,dhi⟩:=projector_stage_return_ready
    A tape v b p used cnctx hb npc nflag Y nvalue nstore
  let d:=runFrom splitProgram A tape v cp
  obtain ⟨cs,hcs,fs,spc,sflag,smem⟩:=split_scan_call A tape d .projector p.work p.R
    (ComputedProjector.roundedProjector b Y) ppc pctx.status d3 d4
    dlo dhi pvalue
  let w:=runFrom splitProgram A tape d cs
  have cw:=split_threshold_context_call d w b p used pctx fs
  have szero : w.naturals 9=0:=by simpa only [if_pos hSafe] using sflag
  let g:=runFrom splitProgram A tape w 4
  obtain ⟨cg,gpc,gmem,gbits,g3,g4⟩:=split_projector_to_rank A tape w b p used spc cw szero
  have gvalue : factorMemoryMatrix p.m g.memory p.work=ComputedProjector.roundedProjector b Y:=by rw [gmem,smem];exact pvalue
  obtain ⟨cr,hcr,fr,rpc,rvalue,rflag,rmem⟩:=split_rank_call A tape g b p.work
    (ComputedProjector.roundedProjector b Y) hb hdecode gpc cg.status cg.precision g3 g4 gvalue
  let u:=runFrom splitProgram A tape g cr
  have cu:=split_threshold_context_call g u b p used cg fr
  have ru : splitRankResult u=some r:=by simpa [hRank,TraceRankControllerVM.boundedRank,hr] using rvalue
  obtain ⟨uflag,ur⟩:= (splitRankResult_some_iff u r).mp ru
  let t:=runFrom splitProgram A tape u 3
  obtain ⟨ct,tpc,tmem,tbits,tr⟩:=split_rank_commit A tape u b p used rpc cu r uflag ur
  have execution : runFrom splitProgram A tape s (cn+(cp+(cs+(4+(cr+3)))))=t:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
  refine ⟨cn+(cp+(cs+(4+(cr+3)))),by nlinarith,?_⟩
  rw [execution]
  refine ⟨ct,tpc,tr,?_,tbits.trans (fr.bits.trans (gbits.trans (fs.bits.trans (fp.bits.trans nbits)))),?_,?_⟩
  · rw [tmem,rmem,gmem,smem];exact pvalue
  · have st:=runFrom_storageInvariant _ A tape s storage (cn+(cp+(cs+(4+(cr+3)))))
    rwa [execution] at st
  · intro a ha
    have hproj : a<p.work ∨ p.work+4*p.m*p.m≤a:=by
      rcases ha with h|h
      · exact Or.inl h
      · right;dsimp [envelope] at h;nlinarith
    exact (congrFun tmem a).trans ((congrFun rmem a).trans ((congrFun gmem a).trans
      ((congrFun smem a).trans ((pout a hproj).trans (nout a (newton_memory_outside _ _ _ ha))))))

#print axioms split_rank_stage_return
end SchurFormal.LocalSplitVM
