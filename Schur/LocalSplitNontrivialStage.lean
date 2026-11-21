module
public import Schur.LocalSplitRankControl
public import Schur.LocalSplitSamplerPrepare
public import Schur.LocalSplitSamplerCall
public import Schur.LocalSplitPaddingStage
public import Schur.LocalSplitRangeSuffix
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_nontrivial_stage_return {n cap r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used nextBit nextEntry : ℕ)
    (h : SplitThresholdContext s b p used) (hr : r≤p.m) (h0 : r≠0) (hfull : r≠p.m)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hell : 1≤p.ell) (hem : p.ell≤p.width) (hwb : p.width≤b) (hJ : 1≤p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hpc : s.pc=122) (hRank : s.naturals 132=r)
    (P : Matrix (Fin p.m) (Fin p.m) ℂ) (O : Matrix (Fin p.m) (Fin r) ℂ)
    (hP : factorMemoryMatrix p.m s.memory p.work=P)
    (hSample : samplerMatrixAt tape s.usedBits used p.cap b p.terms p.ell p.width p.m r=some (O,nextBit,nextEntry))
    (hcap : nextBit≤cap)
    (hSafeO : matrixMagnitudeSafe p.R (qrPadToSquare hr O))
    (hSafeA : matrixMagnitudeSafe p.R (roundedMatrixMul b P (qrPadToSquare hr O)))
    (hSafeQ : matrixMagnitudeSafe p.R (qrHouseholderQ b (roundedMatrixMul b P (qrPadToSquare hr O))))
    (hSafeR : matrixMagnitudeSafe p.R (qrHouseholderR b (roundedMatrixMul b P (qrPadToSquare hr O))))
    (hsep : p.basis+2*p.m*p.m≤p.work) (storage : StorageInvariant s) :
    ∃steps≤512*(p.m*r)*(p.width+p.terms+1)+32768*(p.m+1)^3,
      let t:=runFrom splitProgram A tape s steps
      t.pc=5999 ∧ SplitThresholdContext t b p nextEntry ∧
      t.naturals 132=r ∧ t.usedBits=nextBit ∧
      factorMemoryMatrix p.m t.memory p.basis=qrHouseholderQ b (roundedMatrixMul b P (qrPadToSquare hr O)) ∧
      StorageInvariant t ∧
      ∀a,(a<p.basis ∨ p.basis+2*p.m*p.m≤a)→
        (a<p.work ∨ envelope p.work p.m≤a)→t.memory a=s.memory a := by
  let v:=({s with pc:=130}:MachineState splitProgram)
  have ev:=split_nontrivial_rank_steps A tape s b p used r hpc h hRank h0 hfull
  have fv : SplitCallFrame s v:=⟨h.status,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have cv : SplitThresholdContext v b p used:=split_threshold_context_call s v b p used h fv
  let d:=runFrom splitProgram A tape v 12
  obtain ⟨cd,dpc,dmem,dbits,d3,d4,d5,d6,d7,d8,d9,d18,d19,dr,dcount,dlog,dpi⟩:=
    split_sampler_prepare A tape v b p used r rfl cv hRank
  have dv : samplerMatrixAt tape d.usedBits used p.cap b p.terms p.ell p.width p.m r=some (O,nextBit,nextEntry):=by
    rw [dbits];exact hSample
  obtain ⟨cs,hcs,fs,spc,sbits,sflag,snext,sO,soutside⟩:=split_sampler_some_call A tape d b p used r
    hell hem hb hwb hJ dpc cd.status cd.precision d3 d4 d5 d6 d7 d8 d9 dlog dpi hscaled O nextBit nextEntry dv hcap
  let f:=runFrom splitProgram A tape d cs
  have cf:=split_threshold_context_register_call d f b p used cd fs
  have fr : f.naturals 132=r:=(fs.naturals 132 (by decide)).trans dr
  have fP : factorMemoryMatrix p.m f.memory p.work=P:=by
    have same : factorMemoryMatrix p.m f.memory p.work=factorMemoryMatrix p.m d.memory p.work:=projector_memory_matrix_before (m:=p.m) d.memory f.memory p.work (sampleBase p.work p.m)
      (by dsimp [sampleBase];nlinarith) (fun a ha=>soutside a (Or.inl ha))
    rw [same,dmem];exact hP
  have stf : StorageInvariant f:=runFrom_storageInvariant _ A tape d
    (runFrom_storageInvariant _ A tape v (by simpa only [v,StorageInvariant] using storage) _) _
  obtain ⟨cp,hcp,cpctx,ppc,pflag,pr,pP,pO,pbits,pstore,poutside⟩:=padding_stage_return A tape f b p used nextEntry
    cf hr spc sflag snext fr P O fP sO hSafeO stf
  let g:=runFrom splitProgram A tape f cp
  obtain ⟨cq,hcq,fq,qpc,qctx,qvalue,qstore,qoutside⟩:=range_suffix_return A tape g b p nextEntry cpctx hb hm hsmall
    ppc pflag P (qrPadToSquare hr O) pP pO hSafeA hSafeQ hSafeR hsep pstore
  let t:=runFrom splitProgram A tape g cq
  have execution : runFrom splitProgram A tape s (2+(12+(cs+(cp+cq))))=t:=by
    rw [Operational.runFrom_add,ev,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
  refine ⟨2+(12+(cs+(cp+cq))),by nlinarith,?_⟩
  rw [execution]
  refine ⟨qpc,qctx,(fq.naturals 132 (by decide)).trans pr,fq.bits.trans (pbits.trans sbits),qvalue,qstore,?_⟩
  intro a ha hw
  have sampleOutside : a<sampleBase p.work p.m ∨ sampleBase p.work p.m+2*(p.m*r)≤a:=by
    rcases hw with hw|hw
    · left;dsimp [sampleBase];omega
    · right;have room : sampleBase p.work p.m+2*(p.m*r)≤envelope p.work p.m:=by
        simpa only [Nat.mul_assoc] using sample_room p.work p.m r hr
      omega
  exact (qoutside a ha hw).trans ((poutside a hw).trans ((soutside a sampleOutside).trans (congrFun dmem a)))

#print axioms split_nontrivial_stage_return
end SchurFormal.LocalSplitVM
