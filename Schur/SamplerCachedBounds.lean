module
public import Schur.SamplerCachedKernel
public import Schur.SamplerCachedFrontBounds
public import Schur.SamplerCachedValueBounds
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.SamplerEntryVM
open Operational NativeControl.Compiler SamplerWordPairVM SamplerBinadeVM SamplerLogVM SamplerTrigVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem cached_guard_ready_naturals (s : MachineState cachedEntryProgram) (M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(cachedGuardReady s).naturals r≤M := by
  intro r
  simp only [cachedGuardReady,Function.update_apply]
  split_ifs <;> exact hNat _

theorem cached_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState cachedEntryProgram) (start m ell b J M : ℕ)
    (hell1:1≤ell) (hem:ell≤m) (hb:2≤b) (hmb:m≤b) (hJpos:1≤J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 20=m) (hell:s.naturals 22=ell) (hJ:s.naturals 21=J)
    (hused:s.usedBits=start) (hcap:start+2*m≤cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hwordbudget:6*2^m≤M) (hseriesbudget:(2*J+4)^2≤M)
    (hLiteral:NativeLiteralBound cachedEntryProgram M)
    (hPairLiteral:NativeLiteralBound pairProgram M)
    (hBinadeLiteral:NativeLiteralBound binadeProgram M)
    (hLogLiteral:NativeLiteralBound logProgram M)
    (hTrigLiteral:nativeLiteralBudget trigProgram+2≤M) :
    ∃steps,steps≤256*(m+J+1) ∧
      (runFrom cachedEntryProgram A tape s steps).pc=410 ∧
      (runFrom cachedEntryProgram A tape s steps).status=.running ∧
      (∀r,(runFrom cachedEntryProgram A tape s steps).naturals r≤M) ∧
      ∀t,t≤steps → ∀r,(runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^16) := by
  let j1:=RandomWordVM.readWord tape start m
  let j2:=RandomWordVM.readWord tape (start+m) m
  let d:=m-ell+1
  let F:=13*m+3*d+59
  let x:=runFrom cachedEntryProgram A tape s F
  have hf:=cached_entry_front A tape s start m ell b hpc hs hp hm hell hused hcap hb hmb
  dsimp only at hf
  obtain ⟨xpc,xs,xp,xmem,xb,x18,x19,x20,x21,xz,xf,xlo,xhi,xu,x13,x22⟩:=hf
  have hpow:2^m≤M:=by nlinarith [Nat.zero_le (2^m)]
  have hFront:=cached_entry_front_natural_bounds A tape s start m ell b M
    hpc hs hp hm hell hused hcap hb hmb hell1 hem hM hNat hpow hLiteral hPairLiteral
  have hXNat:∀r,x.naturals r≤M:=hFront.1
  have hFrontPrefix:∀t,t≤F → ∀r,(runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^16):=by
    intro t ht r
    exact (hFront.2 t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hF:F≤16*m+62:=by dsimp [F,d];omega
  have hj1:j1<2^m:=RandomWordVM.readWord_lt tape start m
  have hj2:j2<2^m:=RandomWordVM.readWord_lt tape (start+m) m
  have hWordBudget:6*(j1+1)≤M:=
    (Nat.mul_le_mul_left 6 (Nat.succ_le_of_lt hj1)).trans hwordbudget
  by_cases hlo:j1<2^d
  · have he:=cached_guard_low_rejected_steps A tape x xpc xs (by rw [x18,xlo];exact hlo)
    refine ⟨F+2,by omega,?_,?_,?_,?_⟩
    · rw [runFrom_add,he];rfl
    · rw [runFrom_add,he];exact xs
    · rw [runFrom_add,he];exact cached_rejected_naturals x M hM hXNat
    · exact prefix_naturals_append A tape s x F 2 (M^(2^16)) rfl hFrontPrefix
        (cached_small_prefix M hM hLiteral A tape x 2 (by decide) hXNat)
  · have hlo':2^d≤j1:=Nat.le_of_not_gt hlo
    by_cases hhi:2^m-2^d<j1
    · have he:=cached_guard_high_rejected_steps A tape x xpc xs
        (by rw [xlo,x18];exact hlo') (by rw [xhi,x18];exact hhi)
      refine ⟨F+3,by omega,?_,?_,?_,?_⟩
      · rw [runFrom_add,he];rfl
      · rw [runFrom_add,he];exact xs
      · rw [runFrom_add,he];exact cached_rejected_naturals x M hM hXNat
      · exact prefix_naturals_append A tape s x F 3 (M^(2^16)) rfl hFrontPrefix
          (cached_small_prefix M hM hLiteral A tape x 3 (by decide) hXNat)
    · have hhi':j1≤2^m-2^d:=Nat.le_of_not_gt hhi
      have hjpos:0<j1:=lt_of_lt_of_le (by positivity : 0<(2:ℕ)^d) hlo'
      obtain ⟨hklo,hkhi⟩:=samplerWord_binade j1 hjpos
      have hk:Nat.log2 j1<m:=(samplerWordReduced_bounds j1 (Nat.log2 j1) m hj1 hklo hkhi).2.2
      have hg:=cached_guard_accepted_steps A tape x xpc xs xz
        (by rw [xlo,x18];exact hlo') (by rw [x18,xhi];exact hhi')
      let q:=cachedGuardReady x
      have qj:q.naturals 11=j1:=by simpa [q,cachedGuardReady] using x18
      have qm:q.naturals 12=m:=by simpa [q,cachedGuardReady] using x20
      have qJ:q.naturals 21=J:=x21.trans hJ
      have q2:realValue (q.reals 13)=samplerReducedLog b J 2:=
        (congrArg realValue x13).trans h2
      have qpi:realValue (q.reals 22)=samplerRoundedPi b J:=
        (congrArg realValue x22).trans hpi
      have hQNat:=cached_guard_ready_naturals x M hXNat
      have hGuardPrefix:=cached_small_prefix M hM hLiteral A tape x 4 (by decide) hXNat
      by_cases hpos:0 < -samplerRangeLog b J (samplerWordReduced j1 (Nat.log2 j1))
          (samplerWordExponent (Nat.log2 j1) m)
      · let V:=4*Nat.log2 j1+35*J+66
        have hValue:=cached_value_success A tape q b J j1 m hb hJpos hjpos hj1 hmb
          (samplerEndpoint m j2) rfl xs xp qj qm xz qJ q2 qpi xu hscaled hpos
        dsimp only at hValue
        have hBounds:=cached_value_success_natural_bounds A tape q b J j1 m M
          hb hJpos hjpos hj1 hmb rfl xs xp qj qm xz qJ q2 hscaled hpos
          hM hQNat hWordBudget hseriesbudget hLiteral hBinadeLiteral hLogLiteral hTrigLiteral
        have hRun:runFrom cachedEntryProgram A tape s (F+(4+V))=
            runFrom cachedEntryProgram A tape q V:=by
          rw [runFrom_add,runFrom_add,hg]
        refine ⟨F+(4+V),by dsimp [V];omega,?_,?_,?_,?_⟩
        · rw [hRun];exact hValue.1
        · rw [hRun];exact hValue.2.1
        · rw [hRun];exact hBounds.1
        · have hTail:=prefix_naturals_append A tape x q 4 V (M^(2^16))
            hg hGuardPrefix hBounds.2
          exact prefix_naturals_append A tape s x F (4+V) (M^(2^16))
            rfl hFrontPrefix hTail
      · let V:=4*Nat.log2 j1+11*J+45
        have hValue:=cached_value_rejected A tape q b J j1 m hb hjpos hj1 hmb
          rfl xs xp qj qm xz qJ q2 hscaled hpos
        dsimp only at hValue
        have hlinear:2*J+2≤M:=by
          have h:2*J+4≤M:=(Nat.le_self_pow (by decide) (2*J+4)).trans hseriesbudget
          omega
        have hBounds:=cached_value_rejected_natural_bounds A tape q b J j1 m M
          hb hjpos hj1 hmb rfl xs xp qj qm xz qJ q2 hscaled hpos
          hM hQNat hWordBudget hlinear hLiteral hBinadeLiteral hLogLiteral
        have hRun:runFrom cachedEntryProgram A tape s (F+(4+V))=
            runFrom cachedEntryProgram A tape q V:=by
          rw [runFrom_add,runFrom_add,hg]
        refine ⟨F+(4+V),by dsimp [V];omega,?_,?_,?_,?_⟩
        · rw [hRun];exact hValue.1
        · rw [hRun];exact hValue.2.1
        · rw [hRun];exact hBounds.1
        · have hTail:=prefix_naturals_append A tape x q 4 V (M^(2^16))
            hg hGuardPrefix hBounds.2
          exact prefix_naturals_append A tape s x F (4+V) (M^(2^16))
            rfl hFrontPrefix hTail

end SchurFormal.SamplerEntryVM
