module
public import Schur.SamplerCachedLogarithm
public import Schur.SamplerBinadeBounds
public import Schur.SamplerLinkedElementaryBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerEntryVM
open Operational NativeControl.Compiler SamplerBinadeVM SamplerLogVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem linked_binade_natural_bounds {Q : Program}
    (e : SubroutineEmbedding binadeProgram Q) (hactive:∀pc,pc≠21 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (b j m M : ℕ)
    (hb:2≤b) (hjpos:0<j) (hj:j<2^m) (hmb:m≤b)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hjreg:s.naturals (e.naturals 11)=j) (hmreg:s.naturals (e.naturals 12)=m)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hbudget:6*(j+1)≤M)
    (hLiteral:NativeLiteralBound binadeProgram M) :
    (∀t,t≤4*Nat.log2 j+17 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^8)) ∧
    ∀r,(runFrom Q A tape s (4*Nat.log2 j+17)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have h:=binade_entry_natural_bounds A tape src b j m M hb hjpos hj hmb
    rfl hs hp hjreg hmreg hM (fun r=>hNat (e.naturals r)) hbudget hLiteral
  have hret:=binade_evaluate_entry A tape src b hb j m hjpos hj hmb
    rfl hs hp hjreg hmreg
  constructor
  · apply subroutine_prefix_naturals_bound e 21 0
      (binade_code_outside 21 (Or.inr (by decide))) hactive A tape s (4*Nat.log2 j+17)
      (M^(2^8)) hpc hret.2.1
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact h.2
  · exact subroutine_return_naturals_bound e 21 0
      (binade_code_outside 21 (Or.inr (by decide))) hactive A tape s (4*Nat.log2 j+17)
      M hpc hret.2.1 hNat h.1

theorem cached_binade_middle_naturals (s : MachineState cachedEntryProgram) (M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(cachedBinadeMiddle s).naturals r≤M := by
  intro r
  simp only [cachedBinadeMiddle,Function.update_apply]
  split_ifs <;> exact hNat _

theorem cached_logarithm_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J j m M : ℕ)
    (hb:2≤b) (hjpos:0<j) (hj:j<2^m) (hmb:m≤b)
    (hpc:s.pc=100) (hs:s.status=.running) (hp:s.precision=some b)
    (hjreg:s.naturals 11=j) (hmreg:s.naturals 12=m)
    (hz:s.naturals 17=0) (hJ:s.naturals 21=J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hwordbudget:6*(j+1)≤M) (hseriesbudget:2*J+2≤M)
    (hLiteral:NativeLiteralBound cachedEntryProgram M)
    (hBinadeLiteral:NativeLiteralBound binadeProgram M)
    (hLogLiteral:NativeLiteralBound logProgram M) :
    (∀r,(runFrom cachedEntryProgram A tape s (4*Nat.log2 j+11*J+39)).naturals r≤M) ∧
    ∀t,t≤4*Nat.log2 j+11*J+39 → ∀r,
      (runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^11) := by
  have he:=entry_binade_call cachedEntryFallback A tape s b j m hb hjpos hj hmb
    hpc hs hp hjreg hmreg
  let L:=4*Nat.log2 j+17
  let f:=runFrom cachedEntryProgram A tape s L
  have fpc:f.pc=121:=he.2.1
  have fs:f.status=.running:=he.1.status
  have fp:f.precision=some b:=he.1.precision.trans hp
  have fz:f.naturals 17=0:=(he.1.naturals 17 (by decide)).trans hz
  have hFBounds:=linked_binade_natural_bounds (entryBinadeEmbedding cachedEntryFallback)
    (fun _ h=>h) A tape s b j m M hb hjpos hj hmb hpc hs hp hjreg hmreg
    hM hNat hwordbudget hBinadeLiteral
  let q:=cachedBinadeMiddle f
  have qJ:q.naturals 4=J:=by
    have h: f.naturals 21=J:=(he.1.naturals 21 (by decide)).trans hJ
    simpa [q,cachedBinadeMiddle] using h
  have qV:realValue (q.reals 5)=samplerWordReduced j (Nat.log2 j):=by
    simpa [q,cachedBinadeMiddle,f,L,cachedEntryProgram] using he.2.2.2.1
  have hQNat:=cached_binade_middle_naturals f M hFBounds.2
  obtain ⟨hklo,hkhi⟩:=samplerWord_binade j hjpos
  have hv:=samplerWordReduced_bounds j (Nat.log2 j) m hj hklo hkhi
  have hl:=entry_logV_call cachedEntryFallback A tape q b J hb
    (samplerWordReduced j (Nat.log2 j)) rfl fs fp qJ qV hv.1 hv.2.1.le hscaled
  let g:=runFrom cachedEntryProgram A tape q (11*J+15)
  have gpc:g.pc=156:=hl.2.1
  have gs:g.status=.running:=hl.1.status
  have hGBounds:=linked_log_natural_bounds (entryLogVEmbedding cachedEntryFallback)
    (fun _ h=>h) A tape q b J M rfl fs fp hb qJ
    (by change -1<realValue (q.reals 5);rw [qV];linarith [hv.1])
    hM hQNat hseriesbudget hLogLiteral
  have hMiddle:=cached_binade_middle_steps A tape f fpc fs fz
  have hFinish:=cached_log_middle_steps A tape g gpc gs
  have hCost:4*Nat.log2 j+11*J+39=L+(5+((11*J+15)+2)):=by dsimp [L];omega
  have hRun:runFrom cachedEntryProgram A tape s (L+(5+((11*J+15)+2)))=
      cachedLogMiddle g:=by
    rw [runFrom_add,runFrom_add,hMiddle,runFrom_add,hFinish]
  constructor
  · rw [hCost,hRun]
    exact hGBounds.2
  · have hSmall (u:MachineState cachedEntryProgram) (v:ℕ) (hv:v≤11)
        (hU:∀r,u.naturals r≤M) :
        ∀t,t≤v → ∀r,(runFrom cachedEntryProgram A tape u t).naturals r≤M^(2^11):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape u M v hM hLiteral hU t ht r).trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hv))
    have hLast:=prefix_naturals_append A tape q g (11*J+15) 2 (M^(2^11)) rfl
      hGBounds.1 (hSmall g 2 (by decide) hGBounds.2)
    have hMid:=prefix_naturals_append A tape f q 5 ((11*J+15)+2) (M^(2^11))
      hMiddle (hSmall f 5 (by decide) hFBounds.2) hLast
    rw [hCost]
    exact prefix_naturals_append A tape s f L (5+((11*J+15)+2)) (M^(2^11))
      rfl (fun t ht r=>(hFBounds.1 t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))) hMid

end SchurFormal.SamplerEntryVM
