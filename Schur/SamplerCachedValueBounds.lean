module
public import Schur.SamplerCachedValue
public import Schur.SamplerCachedLogBounds
public import Schur.SamplerCachedPolarBounds
public section
namespace SchurFormal.SamplerEntryVM
open Operational NativeControl.Compiler SamplerBinadeVM SamplerLogVM SamplerTrigVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem cached_small_prefix (M : ℕ) (hM:2≤M)
    (hLiteral:NativeLiteralBound cachedEntryProgram M)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (v : ℕ) (hv:v≤16)
    (hNat:∀r,s.naturals r≤M) :
    ∀t,t≤v → ∀r,(runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^16) := by
  intro t ht r
  exact (runFrom_prefix_naturals_bound A tape s M v hM hLiteral hNat t ht r).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hv))

theorem cached_rejected_naturals (s : MachineState cachedEntryProgram) (M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(cachedRadiusRejected s).naturals r≤M := by
  intro r
  simp only [cachedRadiusRejected,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem cached_value_success_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J j m M : ℕ)
    (hb:2≤b) (hJpos:1≤J) (hjpos:0<j) (hj:j<2^m) (hmb:m≤b)
    (hpc:s.pc=100) (hs:s.status=.running) (hp:s.precision=some b)
    (hjreg:s.naturals 11=j) (hmreg:s.naturals 12=m)
    (hz:s.naturals 17=0) (hJ:s.naturals 21=J)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hpos:0 < -samplerRangeLog b J (samplerWordReduced j (Nat.log2 j))
      (samplerWordExponent (Nat.log2 j) m))
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hwordbudget:6*(j+1)≤M) (hseriesbudget:(2*J+4)^2≤M)
    (hLiteral:NativeLiteralBound cachedEntryProgram M)
    (hBinadeLiteral:NativeLiteralBound binadeProgram M)
    (hLogLiteral:NativeLiteralBound logProgram M)
    (hTrigLiteral:nativeLiteralBudget trigProgram+2≤M) :
    (∀r,(runFrom cachedEntryProgram A tape s (4*Nat.log2 j+35*J+66)).naturals r≤M) ∧
    ∀t,t≤4*Nat.log2 j+35*J+66 → ∀r,
      (runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^16) := by
  let L:=4*Nat.log2 j+11*J+39
  let v:=samplerWordReduced j (Nat.log2 j)
  let e:=samplerWordExponent (Nat.log2 j) m
  have hl:=cached_logarithm_evaluate A tape s b J j m hb hjpos hj hmb
    hpc hs hp hjreg hmreg hz hJ hscaled
  dsimp only at hl
  obtain ⟨tpc,ts,tp,tm,tb,tE,tL,t9,t13,t22,tN⟩:=hl
  let t:=runFrom cachedEntryProgram A tape s L
  have t2:realValue (t.reals 13)=samplerReducedLog b J 2:=
    (congrArg realValue t13).trans h2
  have tz:t.naturals 17=0:=(tN 17 (by decide)).trans hz
  have tJ:t.naturals 21=J:=(tN 21 (by decide)).trans hJ
  have hlinear:2*J+2≤M:=by
    have h:2*J+4≤M:=(Nat.le_self_pow (by decide) (2*J+4)).trans hseriesbudget
    omega
  have hLBounds:=cached_logarithm_natural_bounds A tape s b J j m M hb hjpos hj hmb
    hpc hs hp hjreg hmreg hz hJ hscaled hM hNat hwordbudget hlinear
    hLiteral hBinadeLiteral hLogLiteral
  have hc:=cached_range_radius_success A tape t b J hb v e tpc ts tp tE tL t2 hpos
  let q:=cachedRadiusSuccess (cachedRangePrefix t b) b
  have hQNat:∀r,q.naturals r≤M:=hLBounds.1
  have hPBounds:=cached_polar_natural_bounds A tape q b J M hb hJpos
    rfl ts tp tz tJ hscaled hM hQNat hseriesbudget hLiteral hTrigLiteral
  have hCost:4*Nat.log2 j+35*J+66=L+(6+(24*J+21)):=by dsimp [L] <;> omega
  constructor
  · rw [hCost,runFrom_add,runFrom_add,hc]
    exact hPBounds.1
  · have hSmall:=cached_small_prefix M hM hLiteral A tape t 6 (by decide) hLBounds.1
    have hRest:=prefix_naturals_append A tape t q 6 (24*J+21) (M^(2^16))
      hc hSmall hPBounds.2
    rw [hCost]
    exact prefix_naturals_append A tape s t L (6+(24*J+21)) (M^(2^16)) rfl
      (fun i hi r=>(hLBounds.2 i hi r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))) hRest

theorem cached_value_rejected_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J j m M : ℕ)
    (hb:2≤b) (hjpos:0<j) (hj:j<2^m) (hmb:m≤b)
    (hpc:s.pc=100) (hs:s.status=.running) (hp:s.precision=some b)
    (hjreg:s.naturals 11=j) (hmreg:s.naturals 12=m)
    (hz:s.naturals 17=0) (hJ:s.naturals 21=J)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hbad:¬ 0 < -samplerRangeLog b J (samplerWordReduced j (Nat.log2 j))
      (samplerWordExponent (Nat.log2 j) m))
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hwordbudget:6*(j+1)≤M) (hseriesbudget:2*J+2≤M)
    (hLiteral:NativeLiteralBound cachedEntryProgram M)
    (hBinadeLiteral:NativeLiteralBound binadeProgram M)
    (hLogLiteral:NativeLiteralBound logProgram M) :
    (∀r,(runFrom cachedEntryProgram A tape s (4*Nat.log2 j+11*J+45)).naturals r≤M) ∧
    ∀t,t≤4*Nat.log2 j+11*J+45 → ∀r,
      (runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^16) := by
  let L:=4*Nat.log2 j+11*J+39
  let v:=samplerWordReduced j (Nat.log2 j)
  let e:=samplerWordExponent (Nat.log2 j) m
  have hl:=cached_logarithm_evaluate A tape s b J j m hb hjpos hj hmb
    hpc hs hp hjreg hmreg hz hJ hscaled
  dsimp only at hl
  obtain ⟨tpc,ts,tp,tm,tb,tE,tL,t9,t13,t22,tN⟩:=hl
  let t:=runFrom cachedEntryProgram A tape s L
  have t2:realValue (t.reals 13)=samplerReducedLog b J 2:=
    (congrArg realValue t13).trans h2
  have hLBounds:=cached_logarithm_natural_bounds A tape s b J j m M hb hjpos hj hmb
    hpc hs hp hjreg hmreg hz hJ hscaled hM hNat hwordbudget hseriesbudget
    hLiteral hBinadeLiteral hLogLiteral
  have hc:=cached_range_radius_rejected A tape t b J hb v e tpc ts tp tE tL t2 hbad
  have hCost:4*Nat.log2 j+11*J+45=L+6:=by dsimp [L] <;> omega
  constructor
  · rw [hCost,runFrom_add,hc]
    exact cached_rejected_naturals (cachedRangePrefix t b) M hM hLBounds.1
  · rw [hCost]
    exact prefix_naturals_append A tape s t L 6 (M^(2^16)) rfl
      (fun i hi r=>(hLBounds.2 i hi r).trans
        (Nat.pow_le_pow_right (by omega) (by decide)))
      (cached_small_prefix M hM hLiteral A tape t 6 (by decide) hLBounds.1)

end SchurFormal.SamplerEntryVM
