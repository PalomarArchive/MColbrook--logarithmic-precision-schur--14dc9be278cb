module
public import Schur.LocalSplitNormalCounters
public import Schur.LocalSplitSamplerPrepareBounds
public import Schur.LocalSplitPaddingBounds
public import Schur.LocalSplitRangeAllBounds
public import Schur.LocalSplitRankControl
public import Schur.LocalSplitSamplerPrepare
public import Schur.LocalSplitSamplerAccountedCall
public import Schur.LocalSplitMemoryBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem split_nontrivial_all_paths_bounded {n cap r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hr : r ≤ p.m) (h0 : r≠0) (hfull : r≠p.m)
    (hb : 2 ≤ b) (hm : 1 ≤ p.m) (hsmall : (p.m:ℝ)*roundingUnit b ≤ 1/128)
    (hell : 1 ≤ p.ell) (hem : p.ell ≤ p.width) (hwb : p.width ≤ b) (hJ : 1 ≤ p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (hpc : s.pc=122) (hRank : s.naturals 132=r)
    (hused : used ≤ p.cap)
    (hcap : used+p.m*r ≤ p.cap → s.usedBits+2*p.width*(p.m*r) ≤ cap)
    (hsep : p.basis+2*p.m*p.m ≤ p.work) (storage : StorageInvariant s)
    (M : ℕ) (res : SplitNaturalResources p M) (hNat : ∀j,s.naturals j ≤ M) :
    ∃steps ≤ 512*(p.m*r)*(p.width+p.terms+1)+32768*(p.m+1)^3,
      SplitAllPathsReturn s (runFrom splitProgram A tape s steps) b p used ∧
      (∀j,(runFrom splitProgram A tape s steps).naturals j ≤ M) ∧
      (∀u,u ≤ steps → ∀j,(runFrom splitProgram A tape s u).naturals j ≤ M^(2^64)) ∧
      SplitNormalCounters s (runFrom splitProgram A tape s steps) p used := by
  let v:=({s with pc:=130}:MachineState splitProgram)
  have ev:=split_nontrivial_rank_steps A tape s b p used r hpc h hRank h0 hfull
  have fv : SplitCallFrame s v:=⟨h.status,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have cv : SplitThresholdContext v b p used:=split_threshold_context_call s v b p used h fv
  let d:=runFrom splitProgram A tape v 12
  obtain ⟨cd,dpc,dmem,dbits,d3,d4,d5,d6,d7,d8,d9,d18,d19,dr,dcount,dlog,dpi⟩:=
    split_sampler_prepare A tape v b p used r rfl cv hRank
  have bd:=split_sampler_prepare_natural_bounds A tape v b p used r M rfl cv hRank hr res hNat
  have beginPrefix:=split_fixed_prefix A tape s M 2 res.literals hNat (by decide)
  have dcap : used+p.m*r ≤ p.cap → d.usedBits+2*p.width*(p.m*r) ≤ cap:=by
    rw [dbits];exact hcap
  obtain ⟨cs,hcs,fs,spc,sbits,sflag,snext,soutside,sfit,fNat,fPrefix,saccount⟩:=split_sampler_all_paths_accounted_call A tape d b p used r
    hell hem hb hwb hJ dpc cd.status cd.precision d3 d4 d5 d6 d7 d8 d9 dlog dpi hscaled dcap M res bd.1 hr hused
  let f:=runFrom splitProgram A tape d cs
  have cf:=split_threshold_context_register_call d f b p used cd fs
  have fr : f.naturals 132=r:=(fs.naturals 132 (by decide)).trans dr
  have stf : StorageInvariant f:=runFrom_storageInvariant _ A tape d
    (runFrom_storageInvariant _ A tape v (by simpa only [v,StorageInvariant] using storage) 12) cs
  have sampleOutside (a : ℕ) (hw : a < p.work ∨ envelope p.work p.m ≤ a) :
      a < sampleBase p.work p.m ∨ sampleBase p.work p.m+2*(p.m*r) ≤ a:=by
    rcases hw with hw|hw
    · left;dsimp [sampleBase];omega
    · right
      have room : sampleBase p.work p.m+2*(p.m*r) ≤ envelope p.work p.m:=by
        simpa only [Nat.mul_assoc] using sample_room p.work p.m r hr
      omega
  have before (a : ℕ) (hw : a < p.work ∨ envelope p.work p.m ≤ a) : f.memory a=s.memory a:=
    (soutside a (sampleOutside a hw)).trans (congrFun dmem a)
  have bitsBound : f.usedBits ≤ s.usedBits+2*p.width*(p.m*p.m):=by
    have countBound:=Nat.mul_le_mul_left p.m hr
    have packetBound:=Nat.mul_le_mul_left (2*p.width) countBound
    have current : f.usedBits ≤ d.usedBits+2*p.width*(p.m*r):=sbits
    rw [dbits] at current
    exact current.trans (Nat.add_le_add_left packetBound s.usedBits)
  have fLift : ∀u,u ≤ cs → ∀j,(runFrom splitProgram A tape d u).naturals j ≤ M^(2^64):=
    fun u hu j=>(fPrefix u hu j).trans (Nat.pow_le_pow_right (by have hM:=res.two;omega) (by decide))
  by_cases accepted : f.naturals 15=0
  · have currentNext : f.naturals 8=(if f.naturals 15=0 then used+p.m*r else used):=snext
    have next : f.naturals 8=used+p.m*r:=by rw [currentNext,if_pos accepted]
    have fit : used+p.m*r ≤ p.cap:=sfit accepted
    let P:=factorMemoryMatrix p.m f.memory p.work
    let O : Matrix (Fin p.m) (Fin r) ℂ:=fun i j=>memoryComplex f.memory (sampleBase p.work p.m) r i.val j.val
    obtain ⟨cp,hcp,cg,gpc,gflag,gr,gP,gO,gbits,sg,gNat,gPrefix,goutside⟩:=padding_stage_bounded A tape f b p used (used+p.m*r)
      cf hr spc accepted next fr P O rfl (fun _ _=>rfl) stf M res fNat
    let g:=runFrom splitProgram A tape f cp
    obtain ⟨cq,hcq,result,tNat,tPrefix⟩ : ∃cq ≤ 16384*(p.m+1)^3,
        SplitLateReturn g (runFrom splitProgram A tape g cq) b p (used+p.m*r) ∧
        (∀j,(runFrom splitProgram A tape g cq).naturals j ≤ M) ∧
        (∀u,u ≤ cq → ∀j,(runFrom splitProgram A tape g u).naturals j ≤ M^(2^64)):=by
      by_cases safe : g.naturals 9=0
      · exact range_suffix_all_paths_bounded A tape g b p (used+p.m*r) cg hb hm hsmall gpc safe
          P (qrPadToSquare hr O) gP gO hsep sg M res gNat
      · have finish:=split_guard_rejected_steps A tape g .sample gpc cg.status cg.zero safe
        have result:=split_rejected_late_return A tape g .sample b p (used+p.m*r) cg sg gpc safe
        have br:=split_reject_natural_bounds A tape g .sample M gpc cg.status cg.zero safe res.literals gNat
        have cube : 1 ≤ (p.m+1)^3:=by
          have positive : 0 < (p.m+1)^3:=by positivity
          omega
        refine ⟨3,by omega,?_⟩
        rw [finish]
        refine ⟨result,?_,br.2⟩
        intro j;rw [←finish];exact br.1 j
    let t:=runFrom splitProgram A tape g cq
    have b3:=prefix_naturals_append A tape f g cp cq (M^(2^64)) rfl gPrefix tPrefix
    have b2:=prefix_naturals_append A tape d f cs (cp+cq) (M^(2^64)) rfl fLift b3
    have b1:=prefix_naturals_append A tape v d 12 (cs+(cp+cq)) (M^(2^64)) rfl bd.2 b2
    have full:=prefix_naturals_append A tape s v 2 (12+(cs+(cp+cq))) (M^(2^64)) ev beginPrefix b1
    have normal : SplitNormalCounters s t p used:=by
      constructor
      · intro _
        rw [result.inputs.used,result.rank,gr]
        simp only [h0,hfull,false_or,ite_false]
      · intro _
        have exactSample : f.usedBits=d.usedBits+2*p.width*(p.m*r):=saccount accepted
        rw [result.bits,gbits,exactSample,dbits,result.inputs.used]
        simp only [Nat.add_sub_cancel_left]
        rfl
    have execution : runFrom splitProgram A tape s (2+(12+(cs+(cp+cq))))=t:=by
      rw [Operational.runFrom_add,ev,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
    refine ⟨2+(12+(cs+(cp+cq))),by nlinarith only [hcs,hcp,hcq,hm],?_⟩
    rw [execution]
    refine ⟨⟨result.pc,result.inputs.status,result.inputs.precision,?_,result.flag,Or.inl result.identity,?_,?_,result.storage,?_⟩,tNat,full,normal⟩
    · rw [result.bits,gbits];exact bitsBound
    · intro _;rw [result.rank,gr];exact hr
    · rw [result.inputs.used];exact ⟨Nat.le_add_right used (p.m*r),fit⟩
    · intro a ha hw
      exact (result.memory a ha hw).trans ((goutside a hw).trans (before a hw))
  · have finish:=split_guard_rejected_steps A tape f .sampler spc cf.status cf.zero accepted
    have result:=split_rejected_late_return A tape f .sampler b p used cf stf spc accepted
    have br:=split_reject_natural_bounds A tape f .sampler M spc cf.status cf.zero accepted res.literals fNat
    have b2:=prefix_naturals_append A tape d f cs 3 (M^(2^64)) rfl fLift br.2
    have b1:=prefix_naturals_append A tape v d 12 (cs+3) (M^(2^64)) rfl bd.2 b2
    have full:=prefix_naturals_append A tape s v 2 (12+(cs+3)) (M^(2^64)) ev beginPrefix b1
    have returnedNat : ∀j,(splitRejected f).naturals j ≤ M:=by rw [←finish];exact br.1
    have normal:=split_rejected_normal_counters s (splitRejected f) p used (by simp [splitRejected])
    have execution : runFrom splitProgram A tape s (2+(12+(cs+3)))=splitRejected f:=by
      rw [Operational.runFrom_add,ev,Operational.runFrom_add,Operational.runFrom_add,finish]
    have cube : 1 ≤ (p.m+1)^3:=by
      have positive : 0 < (p.m+1)^3:=by positivity
      omega
    refine ⟨2+(12+(cs+3)),by omega,?_⟩
    rw [execution]
    refine ⟨⟨result.pc,result.inputs.status,result.inputs.precision,?_,result.flag,Or.inl result.identity,?_,?_,result.storage,?_⟩,returnedNat,full,normal⟩
    · rw [result.bits];exact bitsBound
    · intro impossible
      have one : (splitRejected f).naturals 134=1:=by simp [splitRejected]
      omega
    · rw [result.inputs.used];exact ⟨le_rfl,hused⟩
    · intro a ha hw
      exact (result.memory a ha hw).trans (before a hw)

end SchurFormal.LocalSplitVM
