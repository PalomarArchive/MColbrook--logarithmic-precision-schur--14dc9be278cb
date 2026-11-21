module

public import Schur.SamplerCachedPrefix
public import Schur.SamplerEntryNativeCalls
public import Schur.SamplerCachedArithmetic

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem cached_code_67 : cachedEntryProgram.code 67 = .jump 68 :=
  entryPowerM_return_code cachedEntryFallback

theorem cached_code_68 : cachedEntryProgram.code 68 = .naturalArithmetic .add 24 5 17 69 :=
  entry_control_code cachedEntryFallback 68 (by decide)

theorem cached_code_69 : cachedEntryProgram.code 69 = .naturalArithmetic .sub 25 20 22 70 :=
  entry_control_code cachedEntryFallback 69 (by decide)

theorem cached_code_70 : cachedEntryProgram.code 70 = .naturalArithmetic .add 25 25 16 71 :=
  entry_control_code cachedEntryFallback 70 (by decide)

theorem cached_code_71 : cachedEntryProgram.code 71 = .naturalArithmetic .add 3 25 17 80 :=
  entry_control_code cachedEntryFallback 71 (by decide)

theorem cached_code_87 : cachedEntryProgram.code 87 = .jump 88 :=
  entryPowerD_return_code cachedEntryFallback

theorem cached_code_88 : cachedEntryProgram.code 88 = .naturalArithmetic .add 26 5 17 89 :=
  entry_control_code cachedEntryFallback 88 (by decide)

theorem cached_code_89 : cachedEntryProgram.code 89 = .naturalArithmetic .sub 27 24 26 90 :=
  entry_control_code cachedEntryFallback 89 (by decide)

theorem cached_code_90 : cachedEntryProgram.code 90 = .naturalLess 18 26 400 91 :=
  entry_control_code cachedEntryFallback 90 (by decide)

theorem cached_code_91 : cachedEntryProgram.code 91 = .naturalLess 27 18 400 92 :=
  entry_control_code cachedEntryFallback 91 (by decide)

theorem cached_code_92 : cachedEntryProgram.code 92 = .naturalArithmetic .add 11 18 17 93 :=
  entry_control_code cachedEntryFallback 92 (by decide)

theorem cached_code_93 : cachedEntryProgram.code 93 = .naturalArithmetic .add 12 20 17 100 :=
  entry_control_code cachedEntryFallback 93 (by decide)

theorem cached_code_121 : cachedEntryProgram.code 121 = .jump 122 :=
  entryBinade_return_code cachedEntryFallback

theorem cached_code_122 : cachedEntryProgram.code 122 = .copy 10 0 123 :=
  entry_control_code cachedEntryFallback 122 (by decide)

theorem cached_code_123 : cachedEntryProgram.code 123 = .copy 11 2 124 :=
  entry_control_code cachedEntryFallback 123 (by decide)

theorem cached_code_124 : cachedEntryProgram.code 124 = .copy 5 10 125 :=
  entry_control_code cachedEntryFallback 124 (by decide)

theorem cached_code_125 : cachedEntryProgram.code 125 = .naturalArithmetic .add 4 21 17 130 :=
  entry_control_code cachedEntryFallback 125 (by decide)

theorem cached_code_156 : cachedEntryProgram.code 156 = .jump 157 :=
  entryLogV_return_code cachedEntryFallback

theorem cached_code_157 : cachedEntryProgram.code 157 = .copy 12 2 188 :=
  entry_control_code cachedEntryFallback 157 (by decide)

@[expose] def cachedPowerMiddle (s : MachineState cachedEntryProgram) :
    MachineState cachedEntryProgram :=
  let d := s.naturals 20-s.naturals 22+1
  { s with
    pc := 80
    naturals := Function.update (Function.update
      (Function.update s.naturals 24 (s.naturals 5)) 25 d) 3 d }

theorem cached_power_middle_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram)
    (hpc : s.pc = 67) (hs : s.status = .running)
    (hz : s.naturals 17 = 0) (ho : s.naturals 16 = 1) :
    runFrom cachedEntryProgram A tape s 5 = cachedPowerMiddle s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hz, ho, cached_code_67, cached_code_68,
    cached_code_69, cached_code_70, cached_code_71, cachedPowerMiddle, naturalOperation]

@[expose] def cachedBounds (s : MachineState cachedEntryProgram) :
    MachineState cachedEntryProgram :=
  { s with
    pc := 90
    naturals := Function.update (Function.update s.naturals 26 (s.naturals 5))
      27 (s.naturals 24-s.naturals 5) }

theorem cached_bounds_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram)
    (hpc : s.pc = 87) (hs : s.status = .running) (hz : s.naturals 17 = 0) :
    runFrom cachedEntryProgram A tape s 3 = cachedBounds s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hz, cached_code_87, cached_code_88,
    cached_code_89, cachedBounds, naturalOperation]

@[expose] def cachedGuardReady (s : MachineState cachedEntryProgram) :
    MachineState cachedEntryProgram :=
  { s with
    pc := 100
    naturals := Function.update (Function.update s.naturals 11 (s.naturals 18))
      12 (s.naturals 20) }

theorem cached_guard_accepted_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram)
    (hpc : s.pc = 90) (hs : s.status = .running) (hz : s.naturals 17 = 0)
    (hlo : s.naturals 26 ≤ s.naturals 18) (hhi : s.naturals 18 ≤ s.naturals 27) :
    runFrom cachedEntryProgram A tape s 4 = cachedGuardReady s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hz, not_lt.mpr hlo, not_lt.mpr hhi,
    cached_code_90, cached_code_91, cached_code_92, cached_code_93,
    cachedGuardReady, naturalOperation]

theorem cached_guard_low_rejected_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram)
    (hpc : s.pc = 90) (hs : s.status = .running)
    (hlo : s.naturals 18 < s.naturals 26) :
    runFrom cachedEntryProgram A tape s 2 = cachedRadiusRejected s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hlo, cached_code_90, cached_code_400,
    cachedRadiusRejected]

theorem cached_guard_high_rejected_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram)
    (hpc : s.pc = 90) (hs : s.status = .running)
    (hlo : s.naturals 26 ≤ s.naturals 18) (hhi : s.naturals 27 < s.naturals 18) :
    runFrom cachedEntryProgram A tape s 3 = cachedRadiusRejected s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, not_lt.mpr hlo, hhi,
    cached_code_90, cached_code_91, cached_code_400, cachedRadiusRejected]

@[expose] def cachedBinadeMiddle (s : MachineState cachedEntryProgram) :
    MachineState cachedEntryProgram :=
  { s with
    pc := 130
    reals := Function.update (Function.update
      (Function.update s.reals 10 (s.reals 0)) 11 (s.reals 2)) 5 (s.reals 0)
    naturals := Function.update s.naturals 4 (s.naturals 21) }

theorem cached_binade_middle_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram)
    (hpc : s.pc = 121) (hs : s.status = .running) (hz : s.naturals 17 = 0) :
    runFrom cachedEntryProgram A tape s 5 = cachedBinadeMiddle s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hz, cached_code_121, cached_code_122,
    cached_code_123, cached_code_124, cached_code_125, cachedBinadeMiddle, naturalOperation]

@[expose] def cachedLogMiddle (s : MachineState cachedEntryProgram) :
    MachineState cachedEntryProgram :=
  { s with pc := 188, reals := Function.update s.reals 12 (s.reals 2) }

theorem cached_log_middle_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (hpc : s.pc = 156) (hs : s.status = .running) :
    runFrom cachedEntryProgram A tape s 2 = cachedLogMiddle s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, cached_code_156, cached_code_157, cachedLogMiddle]

end SchurFormal.SamplerEntryVM
