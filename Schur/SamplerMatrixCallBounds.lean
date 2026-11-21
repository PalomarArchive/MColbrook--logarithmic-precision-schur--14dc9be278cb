module
public import Schur.SamplerMatrixCall
public import Schur.SamplerCachedBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational SchurFormal.SamplerEntryVM SchurFormal.RandomWordVM
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem matrix_entry_call_with_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start m ell b J:ℕ)
    (hell1:1 ≤ ell) (hem:ell ≤ m) (hb:2 ≤ b) (hmb:m ≤ b) (hJpos:1 ≤ J)
    (hpc:s.pc=30) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 52=m) (hell:s.naturals 54=ell) (hJ:s.naturals 53=J)
    (hused:s.usedBits=start) (hcap:start+2*m ≤ cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (M:ℕ) (hM:2 ≤ M) (hNat:∀r,s.naturals r ≤ M)
    (hwordbudget:6*2^m ≤ M) (hseriesbudget:(2*J+4)^2 ≤ M)
    (hLiteral:NativeControl.Compiler.NativeLiteralBound cachedEntryProgram M)
    (hPairLiteral:NativeControl.Compiler.NativeLiteralBound SamplerWordPairVM.pairProgram M)
    (hBinadeLiteral:NativeControl.Compiler.NativeLiteralBound SamplerBinadeVM.binadeProgram M)
    (hLogLiteral:NativeControl.Compiler.NativeLiteralBound SamplerLogVM.logProgram M)
    (hTrigLiteral:NativeControl.Compiler.nativeLiteralBudget SamplerTrigVM.trigProgram+2 ≤ M) :
    ∃steps,steps ≤ 256*(m+J+1) ∧
      (runFrom matrixProgram A tape s steps).pc=440 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      (runFrom matrixProgram A tape s steps).precision=some b ∧
      (runFrom matrixProgram A tape s steps).memory=s.memory ∧
      (runFrom matrixProgram A tape s steps).usedBits=start+2*m ∧
      matrixEntryResult (runFrom matrixProgram A tape s steps)=
        samplerWordEntry b J ell m (readWord tape start m) (readWord tape (start+m) m) ∧
      (runFrom matrixProgram A tape s steps).reals 13=s.reals 13 ∧
      (runFrom matrixProgram A tape s steps).reals 22=s.reals 22 ∧
      (∀r:Fin 64,r.val<32 → (runFrom matrixProgram A tape s steps).naturals r=s.naturals r) ∧
      (∀j,j<steps → (runFrom matrixProgram A tape s j).pc≠19) ∧
      (∀r,(runFrom matrixProgram A tape s steps).naturals r ≤ M) ∧
      (∀j,j ≤ steps → ∀r,(runFrom matrixProgram A tape s j).naturals r ≤ M^(2^16)) := by
  let e:=matrixEntryEmbedding
  let u:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,hret,ha⟩:=cached_entry_return_active A tape u start m ell b J
    hell1 hem hb hmb hJpos rfl hs hp hm hell hJ hused hcap h2 hpi hscaled
  obtain ⟨boundSteps,hboundSteps,hboundPC,hboundStatus,hreset,hprefix⟩:=
    cached_entry_natural_bounds A tape u start m ell b J M
      hell1 hem hb hmb hJpos rfl hs hp hm hell hJ hused hcap h2 hpi hscaled
      hM (fun r=>hNat (e.naturals r)) hwordbudget hseriesbudget
      hLiteral hPairLiteral hBinadeLiteral hLogLiteral hTrigLiteral
  have htime:boundSteps=steps:=active_return_time_unique A tape u 410 0
    matrixEntryBlock.returnCode boundSteps steps hboundPC hboundStatus hret.pc hret.status
  subst boundSteps
  have hs0:s.pc=e.labels 0 := hpc
  have hrel:StateRelation e.toRegisterEmbedding u s:=projectState_relation e.toRegisterEmbedding 0 s hs0
  have href:=runFrom_subroutine e A tape u s hrel steps (fun j hj _=>ha j hj)
  rcases href with ⟨hpcEnd,hR,hN,hmem,hprec,hbits,hstatus⟩
  have hflag:(runFrom matrixProgram A tape s steps).naturals 55=
      (runFrom cachedEntryProgram A tape u steps).naturals 23:=hN 23
  have h26:(runFrom matrixProgram A tape s steps).reals 26=
      (runFrom cachedEntryProgram A tape u steps).reals 26:=hR 26
  have h27:(runFrom matrixProgram A tape s steps).reals 27=
      (runFrom cachedEntryProgram A tape u steps).reals 27:=hR 27
  have hvalue:matrixEntryResult (runFrom matrixProgram A tape s steps)=
      cachedEntryResult (runFrom cachedEntryProgram A tape u steps) := by
    unfold matrixEntryResult cachedEntryResult
    rw [hflag,h26,h27]
  refine ⟨steps,hsteps,?_,hstatus.trans hret.status,hprec.trans hret.precision,
    hmem.trans hret.memory,hbits.trans hret.usedBits,hvalue.trans hret.value,
    (hR 13).trans hret.logTwo,(hR 22).trans hret.pi,?_,?_,?_,?_⟩
  · rw [hpcEnd,hret.pc]
    rfl
  · intro r hr
    exact subroutine_natural_frame e A tape u s hrel steps
      (fun j hj=>ha j hj) r (by
        intro i heq
        have hv:=congrArg Fin.val heq
        change 32+i.val=r.val at hv
        omega)
  · intro j hj heq
    have hjrel:=runFrom_subroutine e A tape u s hrel j
      (fun k hk hstatus=>ha k (by omega))
    have hlabels:=hjrel.1
    rw [heq] at hlabels
    have hv:=congrArg Fin.val hlabels
    change 19=30+_ at hv
    omega

  · exact subroutine_return_naturals_bound e 410 0 matrixEntryBlock.returnCode
      matrix_entry_active A tape s steps M hs0 hret.status hNat hreset
  · have hMpow:M ≤ M^(2^16):=Nat.le_self_pow (by decide) M
    exact subroutine_prefix_naturals_bound e 410 0 matrixEntryBlock.returnCode
      matrix_entry_active A tape s steps (M^(2^16)) hs0 hret.status
      (fun r=>(hNat r).trans hMpow) hprefix

#print axioms matrix_entry_call_with_bounds
end SchurFormal.SamplerMatrixVM
