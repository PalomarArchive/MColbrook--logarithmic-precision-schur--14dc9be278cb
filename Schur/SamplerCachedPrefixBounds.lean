module
public import Schur.SamplerCachedPrefix
public import Schur.SamplerWordPairBounds
public import Schur.SubroutineReturnBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerEntryVM
open Operational NativeControl.Compiler SamplerWordPairVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem linked_pair_natural_bounds {Q : Program}
    (e : SubroutineEmbedding pairProgram Q) (hactive:∀pc,pc≠39 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState Q) (start m b M : ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running)
    (hm:s.naturals (e.naturals 3)=m) (hused:s.usedBits=start)
    (hcap:start+2*m≤cap) (hb:2≤b) (hmb:m≤b) (hp:s.precision=some b)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^m≤M)
    (hLiteral:NativeLiteralBound pairProgram M) :
    (∀t,t≤10*m+29 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^6)) ∧
    ∀r,(runFrom Q A tape s (10*m+29)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have h:=pair_entry_natural_bounds A tape src start m b M rfl hs hm hused hcap hb hmb hp
    hM (fun r=>hNat (e.naturals r)) hpow hLiteral
  have hret:=pair_sample_return A tape src start m b rfl hs hm hused hcap hb hmb hp
  constructor
  · apply subroutine_prefix_naturals_bound e 39 0
      (pair_code_outside 39 (Or.inr (Or.inr (by decide)))) hactive A tape s (10*m+29)
      (M^(2^6)) hpc hret.2.1
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact h.2
  · exact subroutine_return_naturals_bound e 39 0
      (pair_code_outside 39 (Or.inr (Or.inr (by decide)))) hactive A tape s (10*m+29)
      M hpc hret.2.1 hNat h.1

theorem cached_initialize_naturals (s : MachineState cachedEntryProgram) (b M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(cachedInitialize s b).naturals r≤M := by
  intro r
  simp only [cachedInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem cached_after_words_naturals (s : MachineState cachedEntryProgram) (M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(cachedAfterWords s).naturals r≤M := by
  intro r
  simp only [cachedAfterWords,Function.update_apply]
  split_ifs <;> exact hNat _

theorem cached_word_prefix_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState cachedEntryProgram) (start m b M : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 20=m) (hused:s.usedBits=start)
    (hcap:start+2*m≤cap) (hb:2≤b) (hmb:m≤b)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^m≤M)
    (hLiteral:NativeLiteralBound cachedEntryProgram M)
    (hPairLiteral:NativeLiteralBound pairProgram M) :
    (∀r,(runFrom cachedEntryProgram A tape s (10*m+41)).naturals r≤M) ∧
    ∀t,t≤10*m+41 → ∀r,(runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^6) := by
  let p:=cachedInitialize s b
  have pm:p.naturals 3=m:=by simpa [p,cachedInitialize] using hm
  have hPNat:=cached_initialize_naturals s b M hM hNat
  have he:=entry_pair_call cachedEntryFallback A tape p start m b
    rfl hs pm hused hcap hb hmb hp
  dsimp only at he
  obtain ⟨fpc,fs,fb,fp,fmem,fw1,fw2,fv1,fv2,fr,fn⟩:=he
  let f:=runFrom cachedEntryProgram A tape p (10*m+29)
  have hz:f.naturals 17=0:=by
    have h:=fn 17 (by decide)
    simpa [f,cachedEntryProgram,p,cachedInitialize] using h
  have hBounds:=linked_pair_natural_bounds (entryWordsEmbedding cachedEntryFallback)
    (fun _ h=>h) A tape p start m b M rfl hs pm hused hcap hb hmb hp
    hM hPNat hpow hPairLiteral
  have hInit:=cached_initialize_steps A tape s b hpc hs hp
  have hFinish:=cached_after_words_steps A tape f fpc fs hz
  have hRun:runFrom cachedEntryProgram A tape s (6+((10*m+29)+6))=cachedAfterWords f:=by
    rw [runFrom_add,hInit,runFrom_add,hFinish]
  have hCost:10*m+41=6+((10*m+29)+6):=by omega
  constructor
  · rw [hCost,hRun]
    exact cached_after_words_naturals f M hBounds.2
  · have hFirst:=runFrom_prefix_naturals_bound A tape s M 6 hM hLiteral hNat
    have hLast:=runFrom_prefix_naturals_bound A tape f M 6 hM hLiteral hBounds.2
    have hRest:=prefix_naturals_append A tape p f (10*m+29) 6 (M^(2^6))
      rfl hBounds.1 hLast
    rw [hCost]
    exact prefix_naturals_append A tape s p 6 ((10*m+29)+6) (M^(2^6))
      hInit hFirst hRest

end SchurFormal.SamplerEntryVM
