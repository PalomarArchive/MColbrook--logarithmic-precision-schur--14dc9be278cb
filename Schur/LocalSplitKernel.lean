module
public import Schur.LocalSplitRankStage
public import Schur.LocalSplitNontrivialStage
public import Schur.LocalSplitSourceSuffix
public import Schur.LocalSplitShape
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.LocalSplitWorkspace SchurFormal.SubdivisionValue
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_entry_some {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (C : Matrix (Fin p.m) (Fin p.m) ℂ) (out : LocalSplitResult p.m)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hdecode : 2*p.m+1<2^b) (hell : 1≤p.ell) (hem : p.ell≤p.width)
    (hwb : p.width≤b) (hJ : 1≤p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hpc : s.pc=0) (h : SplitInputs s b p used) (storage : StorageInvariant s)
    (hC : factorMemoryMatrix p.m s.memory p.input=C)
    (hsep : p.input+2*p.m*p.m≤p.work) (hBasis : p.basis+2*p.m*p.m≤p.work)
    (hused : used≤p.cap)
    (hcap : ∀r,r≤p.m→used+p.m*r≤p.cap→s.usedBits+2*p.width*(p.m*r)≤cap)
    (hvalue : localSplitValue tape b p.count p.terms p.ell p.width p.cap p.R p.horizontal p.cut C s.usedBits used=some out) :
    ∃steps≤(p.count+2)*32768*(p.m+1)^3+1024*(p.m+1)^2*(p.width+p.terms+1),
      let t:=runFrom splitProgram A tape s steps
      t.pc=5999 ∧ t.status=.running ∧ t.precision=some b ∧
      t.usedBits=out.nextBit ∧ t.naturals 132=out.rank.val ∧
      t.naturals 133=(if out.rank.val=0 ∨ out.rank.val=p.m then 1 else 0) ∧
      t.naturals 134=0 ∧ t.naturals 135=out.nextEntry ∧
      (if out.rank.val=0 ∨ out.rank.val=p.m then out.basis=1
        else factorMemoryMatrix p.m t.memory p.basis=out.basis) ∧
      StorageInvariant t ∧
      ∀a,(a<p.basis ∨ p.basis+2*p.m*p.m≤a)→
        (a<p.work ∨ envelope p.work p.m≤a)→t.memory a=s.memory a := by
  obtain ⟨Y,hY,hSafe,hRank,hr⟩:=localSplitValue_some_stages tape b p.count p.terms p.ell p.width p.cap
    p.R p.horizontal p.cut C s.usedBits used out hvalue
  obtain ⟨cn,hcn,ctx,npc,nr,nP,nbits,nstore,noutside⟩:=split_rank_stage_return A tape s b p used out.rank.val
    C Y hb hm hsmall hr hdecode hpc h storage hC hsep hY hSafe hRank
  let q:=runFrom splitProgram A tape s cn
  by_cases trivial : out.rank.val=0 ∨ out.rank.val=p.m
  · obtain ⟨ct,hct,tpc,ts,tp,tb,tm,tr,ti,tf,te⟩:=split_trivial_rank_return A tape q b p used out.rank.val npc ctx nr trivial
    let t:=runFrom splitProgram A tape q ct
    have counters:=localSplitValue_some_counters tape b p.count p.terms p.ell p.width p.cap
      p.R p.horizontal p.cut C s.usedBits used out hused hvalue
    have bits : out.nextBit=s.usedBits:=by simpa only [localDraws,if_pos trivial,Nat.mul_zero,Nat.add_zero] using counters.2.1
    have entries : out.nextEntry=used:=by simpa only [localDraws,if_pos trivial,Nat.add_zero] using counters.1
    have execution : runFrom splitProgram A tape s (cn+ct)=t:=Operational.runFrom_add A tape s cn ct
    refine ⟨cn+ct,by nlinarith,?_⟩
    rw [execution]
    refine ⟨tpc,ts,tp,tb.trans (nbits.trans bits.symm),tr,by simpa only [if_pos trivial] using ti,tf,
      te.trans entries.symm,?_,?_,?_⟩
    · simpa only [if_pos trivial] using localSplitValue_trivial_basis tape b p.count p.terms p.ell p.width p.cap
        p.R p.horizontal p.cut C s.usedBits used out hvalue trivial
    · have st:=runFrom_storageInvariant _ A tape s storage (cn+ct)
      rwa [execution] at st
    · intro a _ ha
      exact (congrFun tm a).trans (noutside a ha)
  · obtain ⟨Y',O,nextBit,nextEntry,hr',hy,hsafe,hrank,hsample,hO,hA,hQ,hR,hbasis,hbit,hentry⟩:=
      localSplitValue_some_nontrivial tape b p.count p.terms p.ell p.width p.cap p.R p.horizontal p.cut
        C s.usedBits used out hb hsmall hvalue (fun hz=>trivial (Or.inl hz)) (fun hz=>trivial (Or.inr hz))
    have yy : Y'=Y:=Option.some.inj (hy.symm.trans hY)
    subst Y'
    have sample : samplerMatrixAt tape q.usedBits used p.cap b p.terms p.ell p.width p.m out.rank.val=some (O,nextBit,nextEntry):=by
      rw [nbits];exact hsample
    have sampleInfo:=(samplerMatrixAt_some_iff tape s.usedBits used p.cap b p.terms p.ell p.width p.m out.rank.val O nextBit nextEntry).mp hsample
    have capFit : nextBit≤cap:=by rw [sampleInfo.2.1];exact hcap out.rank.val hr' sampleInfo.1
    obtain ⟨ct,hct,tpc,tctx,tr,tbits,tvalue,tstore,toutside⟩:=split_nontrivial_stage_return A tape q b p used nextBit nextEntry
      ctx hr' (fun hz=>trivial (Or.inl hz)) (fun hz=>trivial (Or.inr hz)) hb hm hsmall hell hem hwb hJ hscaled
      npc nr (ComputedProjector.roundedProjector b Y) O nP sample capFit hO hA hQ hR hBasis nstore
    let t:=runFrom splitProgram A tape q ct
    have execution : runFrom splitProgram A tape s (cn+ct)=t:=Operational.runFrom_add A tape s cn ct
    refine ⟨cn+ct,by have hrr:=Nat.mul_le_mul_left p.m hr';nlinarith,?_⟩
    rw [execution]
    refine ⟨tpc,tctx.status,tctx.precision,tbits.trans hbit.symm,tr,?_,tctx.flag,
      tctx.used.trans hentry.symm,?_,tstore,?_⟩
    · simpa only [if_neg trivial] using tctx.identity
    · simpa only [if_neg trivial,hbasis] using tvalue
    · intro a ha hw
      exact (toutside a ha hw).trans (noutside a hw)

#print axioms split_entry_some
end SchurFormal.LocalSplitVM
