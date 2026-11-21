module
public import Schur.BFSActualPrograms
public import Schur.LocalSplitRequestPrefix
public import Schur.QRStorageFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

/-- The literal rank probe reaches the sole range request before any packet bit
is consumed. Neither a successful packet nor a whole localSplit value is assumed. -/
theorem numerical_request_prefix {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (C : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hb : 2 ≤ b) (hm : 1 ≤ p.m) (hsmall : (p.m:ℝ)*roundingUnit b ≤ 1/128)
    (hdecode : 2*p.m+1<2^b)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 1200 (by decide))
    (h : SplitInputs (projectState (numericalEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s)
      b p used) (storage : StorageInvariant s)
    (hC : factorMemoryMatrix p.m s.memory p.input=C)
    (hsep : p.input+2*p.m*p.m ≤ p.work)
    (probe : localRankValue b p.count p.R p.horizontal p.cut C=some r)
    (hzero : r≠0) (hfull : r≠p.m) (hFit : used+p.m*r ≤ p.cap) :
    ∃steps,steps ≤ p.count*(16384*(p.m+1)^3)+91*p.m*p.m+22*p.m+201 ∧
      let t := runFrom actualLevelProgram A tape s steps
      t.pc=(numericalEmbedding actualLocalSplitKernel).labels 3219 ∧ t.status=.running ∧
      t.precision=some b ∧ t.usedBits=s.usedBits ∧
      t.naturals 192=p.m ∧ t.naturals 193=p.input ∧ t.naturals 196=r ∧
      t.naturals 207=(if p.horizontal then 1 else 0) ∧ realValue (t.reals 160)=p.cut ∧
      t.naturals 82=p.m ∧ t.naturals 83=r ∧ t.naturals 80=used+p.m*r ∧
      t.naturals 80 ≤ t.naturals 73 ∧ factorMemoryMatrix p.m t.memory p.input=C := by
  let e := numericalEmbedding actualLocalSplitKernel
  let u := projectState e.toRegisterEmbedding 0 s
  have uStorage := projectState_storageInvariant e.toRegisterEmbedding 0 s storage
  obtain ⟨T,hT,ctx,pc,bits,rows,cols,rank,reserved,fit,input⟩ :=
    split_probe_request_prefix A tape u b p used r C hb hm hsmall hdecode rfl h uStorage
      hC hsep probe hzero hfull hFit
  let v := runFrom splitProgram A tape u T
  let t := runFrom actualLevelProgram A tape s T
  have avoid := runFrom_prefix_avoids_halt A tape u T ctx.status 5999 0
    actualLocalSplitKernel.returnCode
  have rel := projectState_relation e.toRegisterEmbedding 0 s hpc
  have lift := runFrom_subroutine e A tape u s rel T (fun i hi _=>avoid i hi)
  have hNat (i : Fin (splitProgram.extraNaturals+3)) : t.naturals (e.naturals i)=v.naturals i := lift.2.2.1 i
  have hReal (i : Fin splitProgram.realRegisters) : t.reals (e.reals i)=v.reals i := lift.2.1 i
  have memory : t.memory=v.memory := lift.2.2.2.1
  refine ⟨T,hT,?_,lift.2.2.2.2.2.2.trans ctx.status,
    lift.2.2.2.2.1.trans ctx.precision,lift.2.2.2.2.2.1.trans bits,
    (hNat 128).trans ctx.order,(hNat 129).trans ctx.input,(hNat 132).trans rank,
    (hNat 143).trans ctx.horizontal,?_,(hNat 18).trans rows,(hNat 19).trans cols,
    (hNat 16).trans reserved,?_,?_⟩
  · exact lift.1.trans (congrArg e.labels pc)
  · exact (congrArg realValue (hReal 128)).trans ctx.cut
  · exact (hNat 16).trans_le (fit.trans_eq (hNat 9).symm)
  · rw [memory]
    exact input

end SchurFormal.BFSLevelVM
