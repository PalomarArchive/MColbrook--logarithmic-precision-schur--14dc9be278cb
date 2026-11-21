module

public import Schur.SamplerConstantPrep
public import Schur.SamplerFiniteEntry

/-! Guarded radius and final polar arithmetic of the cached entry code. -/

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem cached_code_188 : cachedEntryProgram.code 188 = .arithmetic .mul 14 11 13 189 :=
  entry_control_code cachedEntryFallback 188 (by decide)

theorem cached_code_189 : cachedEntryProgram.code 189 = .arithmetic .add 14 12 14 190 :=
  entry_control_code cachedEntryFallback 189 (by decide)

theorem cached_code_190 : cachedEntryProgram.code 190 = .literal 15 0 191 :=
  entry_control_code cachedEntryFallback 190 (by decide)

theorem cached_code_191 : cachedEntryProgram.code 191 = .arithmetic .sub 16 15 14 192 :=
  entry_control_code cachedEntryFallback 191 (by decide)

theorem cached_code_192 : cachedEntryProgram.code 192 = .less 15 16 193 400 :=
  entry_control_code cachedEntryFallback 192 (by decide)

theorem cached_code_193 : cachedEntryProgram.code 193 = .squareRoot 17 16 263 :=
  entry_control_code cachedEntryFallback 193 (by decide)

theorem cached_code_263 : cachedEntryProgram.code 263 = .literal 20 2 264 :=
  entry_control_code cachedEntryFallback 263 (by decide)

theorem cached_code_264 : cachedEntryProgram.code 264 = .arithmetic .mul 20 20 22 265 :=
  entry_control_code cachedEntryFallback 264 (by decide)

theorem cached_code_265 : cachedEntryProgram.code 265 = .arithmetic .mul 23 20 9 266 :=
  entry_control_code cachedEntryFallback 265 (by decide)

theorem cached_code_266 : cachedEntryProgram.code 266 = .copy 6 23 267 :=
  entry_control_code cachedEntryFallback 266 (by decide)

theorem cached_code_267 : cachedEntryProgram.code 267 = .natural 7 0 268 :=
  entry_control_code cachedEntryFallback 267 (by decide)

theorem cached_code_268 : cachedEntryProgram.code 268 = .naturalArithmetic .add 4 21 17 270 :=
  entry_control_code cachedEntryFallback 268 (by decide)

theorem cached_code_298 : cachedEntryProgram.code 298 = .jump 299 :=
  entryCos_return_code cachedEntryFallback

theorem cached_code_299 : cachedEntryProgram.code 299 = .copy 24 2 300 :=
  entry_control_code cachedEntryFallback 299 (by decide)

theorem cached_code_300 : cachedEntryProgram.code 300 = .copy 6 23 301 :=
  entry_control_code cachedEntryFallback 300 (by decide)

theorem cached_code_301 : cachedEntryProgram.code 301 = .natural 7 1 302 :=
  entry_control_code cachedEntryFallback 301 (by decide)

theorem cached_code_302 : cachedEntryProgram.code 302 = .naturalArithmetic .add 4 21 17 310 :=
  entry_control_code cachedEntryFallback 302 (by decide)

theorem cached_code_338 : cachedEntryProgram.code 338 = .jump 339 :=
  entrySin_return_code cachedEntryFallback

theorem cached_code_339 : cachedEntryProgram.code 339 = .copy 25 2 340 :=
  entry_control_code cachedEntryFallback 339 (by decide)

theorem cached_code_340 : cachedEntryProgram.code 340 = .arithmetic .mul 26 17 24 341 :=
  entry_control_code cachedEntryFallback 340 (by decide)

theorem cached_code_341 : cachedEntryProgram.code 341 = .arithmetic .mul 27 17 25 410 :=
  entry_control_code cachedEntryFallback 341 (by decide)

theorem cached_code_400 : cachedEntryProgram.code 400 = .natural 23 1 410 :=
  entry_control_code cachedEntryFallback 400 (by decide)

theorem cached_zero_constant : ((cachedEntryProgram.constants 0) : ℝ) = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num

theorem cached_two_constant : ((cachedEntryProgram.constants 2) : ℝ) = 2 := by
  change ((2 : ℚ) : ℝ) = 2
  norm_num

@[expose] noncomputable def cachedRangePrefix (s : MachineState cachedEntryProgram) (b : ℕ) :
    MachineState cachedEntryProgram :=
  let p := roundBits b (realValue (s.reals 11)*realValue (s.reals 13))
  let L := roundBits b (realValue (s.reals 12)+realValue p)
  { s with
    pc := 192
    reals := Function.update (Function.update
      (Function.update s.reals 14 L) 15 (roundBits b 0)) 16 (roundBits b (-realValue L)) }

theorem cached_range_prefix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b : ℕ)
    (hpc : s.pc = 188) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom cachedEntryProgram A tape s 4 = cachedRangePrefix s b := by
  have hz : realValue (roundBits b 0) = 0 := by simp [roundBits, realValue, floatZero]
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hp, cached_code_188, cached_code_189,
    cached_code_190, cached_code_191, cached_zero_constant, cachedRangePrefix, hz, realOperation]

theorem cached_range_prefix_values (s : MachineState cachedEntryProgram)
    (b J : ℕ) (hb : 2 ≤ b) (v : ℝ) (e : ℤ)
    (he : realValue (s.reals 11) = (e : ℝ))
    (hL : realValue (s.reals 12) = samplerReducedLog b J v)
    (h2 : realValue (s.reals 13) = samplerReducedLog b J 2) :
    realValue ((cachedRangePrefix s b).reals 15) = 0 ∧
      realValue ((cachedRangePrefix s b).reals 16) = -samplerRangeLog b J v e := by
  have hz : realValue (roundBits b 0) = 0 := by simp [roundBits, realValue, floatZero]
  constructor
  · simpa [cachedRangePrefix] using hz
  · change realValue (roundBits b (-realValue (roundBits b
      (realValue (s.reals 12)+realValue (roundBits b
        (realValue (s.reals 11)*realValue (s.reals 13))))))) = _
    rw [roundBits_neg_rounded b hb, he, hL, h2]
    rfl

@[expose] noncomputable def cachedRadiusSuccess (s : MachineState cachedEntryProgram) (b : ℕ) :
    MachineState cachedEntryProgram :=
  { s with
    pc := 263
    reals := Function.update s.reals 17 (roundBits b (Real.sqrt (realValue (s.reals 16)))) }

theorem cached_radius_success_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b : ℕ)
    (hpc : s.pc = 192) (hs : s.status = .running) (hp : s.precision = some b)
    (hz : realValue (s.reals 15) = 0) (hpos : 0 < realValue (s.reals 16)) :
    runFrom cachedEntryProgram A tape s 2 = cachedRadiusSuccess s b := by
  have hnonneg : ¬ realValue (s.reals 16) < 0 := not_lt.mpr hpos.le
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hp, hz, hpos, hnonneg,
    cached_code_192, cached_code_193, cachedRadiusSuccess]

@[expose] def cachedRadiusRejected (s : MachineState cachedEntryProgram) :
    MachineState cachedEntryProgram :=
  { s with pc := 410, naturals := Function.update s.naturals 23 1 }

theorem cached_radius_rejected_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram)
    (hpc : s.pc = 192) (hs : s.status = .running)
    (hz : realValue (s.reals 15) = 0) (hbad : ¬ 0 < realValue (s.reals 16)) :
    runFrom cachedEntryProgram A tape s 2 = cachedRadiusRejected s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hz, hbad, cached_code_192,
    cached_code_400, cachedRadiusRejected]

theorem cached_range_radius_success {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J : ℕ) (hb : 2 ≤ b) (v : ℝ) (e : ℤ)
    (hpc : s.pc = 188) (hs : s.status = .running) (hp : s.precision = some b)
    (he : realValue (s.reals 11) = (e : ℝ))
    (hL : realValue (s.reals 12) = samplerReducedLog b J v)
    (h2 : realValue (s.reals 13) = samplerReducedLog b J 2)
    (hpos : 0 < -samplerRangeLog b J v e) :
    runFrom cachedEntryProgram A tape s 6 =
      cachedRadiusSuccess (cachedRangePrefix s b) b := by
  have hv := cached_range_prefix_values s b J hb v e he hL h2
  have hpref : 0 < realValue ((cachedRangePrefix s b).reals 16) := by
    rw [hv.2]
    exact hpos
  rw [show 6=4+2 by omega, runFrom_add, cached_range_prefix_steps A tape s b hpc hs hp]
  exact cached_radius_success_steps A tape (cachedRangePrefix s b) b rfl hs hp hv.1 hpref

theorem cached_radius_reference_value (s : MachineState cachedEntryProgram)
    (b J : ℕ) (hb : 2 ≤ b) (v : ℝ) (e : ℤ)
    (he : realValue (s.reals 11) = (e : ℝ))
    (hL : realValue (s.reals 12) = samplerReducedLog b J v)
    (h2 : realValue (s.reals 13) = samplerReducedLog b J 2) :
    realValue ((cachedRadiusSuccess (cachedRangePrefix s b) b).reals 17) =
      samplerRadius b J v e := by
  have hv := cached_range_prefix_values s b J hb v e he hL h2
  change qrRoundReal b (Real.sqrt (realValue ((cachedRangePrefix s b).reals 16))) = _
  rw [hv.2]
  rfl

end SchurFormal.SamplerEntryVM
