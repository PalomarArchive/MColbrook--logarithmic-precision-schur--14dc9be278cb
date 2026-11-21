module

public import Schur.SamplerCachedArithmetic

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance cachedPolarLinked_reals :
    NeZero (linkedProgram entryShape entryConstants cachedEntryFallback entryBlocks).realRegisters :=
  ⟨by change (32 : ℕ) ≠ 0; decide⟩

@[expose] noncomputable def cachedAngleReady (s : MachineState cachedEntryProgram) (b : ℕ) :
    MachineState cachedEntryProgram :=
  let P := roundBits b (2*realValue (s.reals 22))
  let theta := roundBits b (realValue P*realValue (s.reals 9))
  { s with
    pc := 270
    reals := Function.update (Function.update (Function.update s.reals 20 P) 23 theta) 6 theta
    naturals := Function.update (Function.update s.naturals 7 0) 4 (s.naturals 21) }

theorem cached_angle_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b : ℕ) (hb : 2 ≤ b)
    (hpc : s.pc = 263) (hs : s.status = .running) (hp : s.precision = some b)
    (hz : s.naturals 17 = 0) :
    runFrom cachedEntryProgram A tape s 6 = cachedAngleReady s b := by
  have htwo : realValue (roundBits b 2) = 2 := by
    simpa only [zpow_one] using roundBits_exact_powerTwo b hb 1
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hp, hz, cached_code_263, cached_code_264,
    cached_code_265, cached_code_266, cached_code_267, cached_code_268,
    cached_two_constant, htwo, cachedAngleReady, realOperation, naturalOperation]

theorem cached_angle_value (s : MachineState cachedEntryProgram)
    (b J : ℕ) (hb : 2 ≤ b) (angular : ℝ)
    (hpi : realValue (s.reals 22) = samplerRoundedPi b J)
    (hu : realValue (s.reals 9) = angular) :
    realValue ((cachedAngleReady s b).reals 6) = samplerAngle b J angular ∧
      realValue ((cachedAngleReady s b).reals 23) = samplerAngle b J angular := by
  have hd := qrRoundReal_scaled_stored b hb (samplerRoundedPi b J)
    (samplerRoundedPi_stored b hb J) 1
  have hd' : qrRoundReal b (2*samplerRoundedPi b J) = 2*samplerRoundedPi b J := by
    simpa only [zpow_one, mul_comm] using hd
  have hv : realValue (roundBits b
      (realValue (roundBits b (2*realValue (s.reals 22)))*realValue (s.reals 9))) =
      samplerAngle b J angular := by
    change qrRoundReal b (qrRoundReal b (2*realValue (s.reals 22))*realValue (s.reals 9)) = _
    rw [hpi, hu, hd']
    rfl
  exact ⟨hv, hv⟩

@[expose] def cachedAfterCos (s : MachineState cachedEntryProgram) :
    MachineState cachedEntryProgram :=
  { s with
    pc := 310
    reals := Function.update (Function.update s.reals 24 (s.reals 2)) 6 (s.reals 23)
    naturals := Function.update (Function.update s.naturals 7 1) 4 (s.naturals 21) }

theorem cached_after_cos_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram)
    (hpc : s.pc = 298) (hs : s.status = .running) (hz : s.naturals 17 = 0) :
    runFrom cachedEntryProgram A tape s 5 = cachedAfterCos s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hz, cached_code_298, cached_code_299,
    cached_code_300, cached_code_301, cached_code_302, cachedAfterCos, naturalOperation]

@[expose] noncomputable def cachedPolarFinish (s : MachineState cachedEntryProgram) (b : ℕ) :
    MachineState cachedEntryProgram :=
  { s with
    pc := 410
    reals := Function.update (Function.update (Function.update s.reals 25 (s.reals 2))
      26 (roundBits b (realValue (s.reals 17)*realValue (s.reals 24))))
      27 (roundBits b (realValue (s.reals 17)*realValue (s.reals 2))) }

theorem cached_polar_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b : ℕ)
    (hpc : s.pc = 338) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom cachedEntryProgram A tape s 4 = cachedPolarFinish s b := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hp, cached_code_338, cached_code_339,
    cached_code_340, cached_code_341, cachedPolarFinish, realOperation]

theorem cached_polar_finish_value (s : MachineState cachedEntryProgram)
    (b J : ℕ) (v angular : ℝ) (e : ℤ)
    (hr : realValue (s.reals 17) = samplerRadius b J v e)
    (hc : realValue (s.reals 24) = samplerRoundedTrig b J (samplerAngle b J angular) 0)
    (hs : realValue (s.reals 2) = samplerRoundedTrig b J (samplerAngle b J angular) 1) :
    (⟨realValue ((cachedPolarFinish s b).reals 26),
      realValue ((cachedPolarFinish s b).reals 27)⟩ : ℂ) =
      samplerFiniteEntry b J v e angular := by
  rw [samplerFiniteEntry, samplerPolarProduct_components]
  apply Complex.ext <;>
    simp [cachedPolarFinish, samplerApproxCircle, hr, hc, hs, qrRoundReal]



theorem cached_polar_evaluate {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J : ℕ) (hb : 2 ≤ b) (hJpos : 1 ≤ J)
    (v angular : ℝ) (e : ℤ)
    (hpc : s.pc = 263) (hs : s.status = .running) (hp : s.precision = some b)
    (hz : s.naturals 17 = 0) (hJ : s.naturals 21 = J)
    (hpi : realValue (s.reals 22) = samplerRoundedPi b J)
    (hu : realValue (s.reals 9) = angular)
    (hr : realValue (s.reals 17) = samplerRadius b J v e)
    (hscaled : roundingUnit b * ((J : ℝ)+1)^2 ≤ 1/(2 : ℝ)^60) :
    let t := runFrom cachedEntryProgram A tape s (24*J+21)
    t.pc = 410 ∧ t.status = .running ∧ t.precision = some b ∧
      t.memory = s.memory ∧ t.usedBits = s.usedBits ∧
      t.naturals 23 = s.naturals 23 ∧ t.reals 13 = s.reals 13 ∧
      t.reals 22 = s.reals 22 ∧
      (⟨realValue (t.reals 26), realValue (t.reals 27)⟩ : ℂ) =
        samplerFiniteEntry b J v e angular := by
  let theta := samplerAngle b J angular
  let p := cachedAngleReady s b
  have pv := cached_angle_value s b J hb angular hpi hu
  have pJ : p.naturals 4 = J := by simpa [p, cachedAngleReady] using hJ
  have po : p.naturals 7 = 0 := by simp [p, cachedAngleReady]
  have hc := entry_cos_call cachedEntryFallback A tape p b J hb hJpos theta
    rfl hs hp pJ po pv.1 hscaled
  let f := runFrom cachedEntryProgram A tape p (12*(J-1)+15)
  have fpc : f.pc = 298 := hc.2.1
  have fs : f.status = .running := hc.1.status
  have fp : f.precision = some b := hc.1.precision.trans hp
  have fz : f.naturals 17 = 0 := (hc.1.naturals 17 (by decide)).trans hz
  have fJ : f.naturals 21 = J := (hc.1.naturals 21 (by decide)).trans hJ
  have ftheta : realValue (f.reals 23) = theta :=
    (congrArg realValue (hc.1.reals 23 (by decide))).trans pv.2
  have fr : realValue (f.reals 17) = samplerRadius b J v e :=
    (congrArg realValue (hc.1.reals 17 (by decide))).trans hr
  have fflag : f.naturals 23 = s.naturals 23 := hc.1.naturals 23 (by decide)
  have fl2 : f.reals 13 = s.reals 13 := hc.1.reals 13 (by decide)
  have fpi : f.reals 22 = s.reals 22 := hc.1.reals 22 (by decide)
  let q := cachedAfterCos f
  have qJ : q.naturals 4 = J := by simpa [q, cachedAfterCos] using fJ
  have qo : q.naturals 7 = 1 := by simp [q, cachedAfterCos]
  have qt : realValue (q.reals 6) = theta := by simpa [q, cachedAfterCos] using ftheta
  have qc : realValue (q.reals 24) = samplerRoundedTrig b J theta 0 := by
    simpa [q, cachedAfterCos, f, cachedEntryProgram] using hc.2.2
  have hsin := entry_sin_call cachedEntryFallback A tape q b J hb hJpos theta
    rfl fs fp qJ qo qt hscaled
  let g := runFrom cachedEntryProgram A tape q (12*(J-1)+15)
  have gpc : g.pc = 338 := hsin.2.1
  have gs : g.status = .running := hsin.1.status
  have gp : g.precision = some b := hsin.1.precision.trans fp
  have gr : realValue (g.reals 17) = samplerRadius b J v e :=
    (congrArg realValue (hsin.1.reals 17 (by decide))).trans fr
  have gc : realValue (g.reals 24) = samplerRoundedTrig b J theta 0 :=
    (congrArg realValue (hsin.1.reals 24 (by decide))).trans qc
  have gflag : g.naturals 23 = s.naturals 23 :=
    (hsin.1.naturals 23 (by decide)).trans fflag
  have gl2 : g.reals 13 = s.reals 13 := (hsin.1.reals 13 (by decide)).trans fl2
  have gpi : g.reals 22 = s.reals 22 := (hsin.1.reals 22 (by decide)).trans fpi
  have gm : g.memory = s.memory := hsin.1.memory.trans hc.1.memory
  have gb : g.usedBits = s.usedBits := hsin.1.usedBits.trans hc.1.usedBits
  have hv := cached_polar_finish_value g b J v angular e gr gc hsin.2.2
  change (runFrom cachedEntryProgram A tape s (24*J+21)).pc = 410 ∧ _
  rw [show 24*J+21 = 6+((12*(J-1)+15)+(5+((12*(J-1)+15)+4))) by omega,
    runFrom_add, cached_angle_steps A tape s b hb hpc hs hp hz, runFrom_add,
    runFrom_add, cached_after_cos_steps A tape f fpc fs fz, runFrom_add,
    cached_polar_finish_steps A tape g b gpc gs gp]
  exact ⟨rfl, gs, gp, gm, gb, gflag, gl2, gpi, hv⟩

end SchurFormal.SamplerEntryVM
