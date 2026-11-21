module

public import Schur.SamplerEntryScalarCalls
public import Schur.StoredSign
public import Schur.SamplerStoredValues

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational

local instance prepLinked_reals (fallback : Fin 411 → ShapeCode entryShape) :
    NeZero (linkedProgram entryShape entryConstants fallback entryBlocks).realRegisters :=
  ⟨by change (32 : ℕ) ≠ 0; decide⟩

local instance prepLinked_literals (fallback : Fin 411 → ShapeCode entryShape) :
    NeZero (linkedProgram entryShape entryConstants fallback entryBlocks).literals :=
  ⟨by change (5 : ℕ) ≠ 0; decide⟩
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem entry_real_constant_0 (fallback : Fin 411 → ShapeCode entryShape) :
    (((linkedProgram entryShape entryConstants fallback entryBlocks).constants 0) : ℝ) = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num

theorem entry_real_constant_1 (fallback : Fin 411 → ShapeCode entryShape) :
    (((linkedProgram entryShape entryConstants fallback entryBlocks).constants 1) : ℝ) = 1 := by
  change ((1 : ℚ) : ℝ) = 1
  norm_num

theorem entry_real_constant_2 (fallback : Fin 411 → ShapeCode entryShape) :
    (((linkedProgram entryShape entryConstants fallback entryBlocks).constants 2) : ℝ) = 2 := by
  change ((2 : ℚ) : ℝ) = 2
  norm_num

theorem entry_real_constant_3 (fallback : Fin 411 → ShapeCode entryShape) :
    (((linkedProgram entryShape entryConstants fallback entryBlocks).constants 3) : ℝ) = 4 := by
  change ((4 : ℚ) : ℝ) = 4
  norm_num

theorem entry_real_constant_4 (fallback : Fin 411 → ShapeCode entryShape) :
    (((linkedProgram entryShape entryConstants fallback entryBlocks).constants 4) : ℝ) = 16 := by
  change ((16 : ℚ) : ℝ) = 16
  norm_num

theorem prep_real_constant_0 : ((constantPrepProgram.constants 0) : ℝ) = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num

theorem prep_real_constant_1 : ((constantPrepProgram.constants 1) : ℝ) = 1 := by
  change ((1 : ℚ) : ℝ) = 1
  norm_num

theorem prep_real_constant_2 : ((constantPrepProgram.constants 2) : ℝ) = 2 := by
  change ((2 : ℚ) : ℝ) = 2
  norm_num

theorem prep_real_constant_3 : ((constantPrepProgram.constants 3) : ℝ) = 4 := by
  change ((4 : ℚ) : ℝ) = 4
  norm_num

theorem prep_real_constant_4 : ((constantPrepProgram.constants 4) : ℝ) = 16 := by
  change ((16 : ℚ) : ℝ) = 16
  norm_num

theorem entry_state_ext {fallback : Fin 411 → ShapeCode entryShape}
    {s t : EntryState fallback}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

theorem prep_code_0 : constantPrepProgram.code 0 = .natural 17 0 1 :=
  entry_control_code constantPrepFallback 0 (by decide)

theorem prep_code_1 : constantPrepProgram.code 1 = .literal 5 2 2 :=
  entry_control_code constantPrepFallback 1 (by decide)

theorem prep_code_2 : constantPrepProgram.code 2 = .naturalArithmetic .add 4 21 17 130 :=
  entry_control_code constantPrepFallback 2 (by decide)

@[expose] noncomputable def prepInitialize (s : MachineState constantPrepProgram) (b : ℕ) :
    MachineState constantPrepProgram :=
  { s with
    pc := 130
    reals := Function.update s.reals 5 (roundBits b 2)
    naturals := Function.update (Function.update s.naturals 17 0) 4 (s.naturals 21) }

theorem prep_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState constantPrepProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom constantPrepProgram A tape s 3 = prepInitialize s b := by
  apply @entry_state_ext constantPrepFallback
  all_goals simp [runFrom, transition, hpc, hs, hp, prep_code_0, prep_code_1, prep_code_2, prep_real_constant_2,
    prepInitialize, naturalOperation]



theorem prep_code_156 : constantPrepProgram.code 156 = .jump 157 :=
  entryLogV_return_code constantPrepFallback
theorem prep_code_157 : constantPrepProgram.code 157 = .copy 13 2 194 :=
  entry_control_code constantPrepFallback 157 (by decide)
theorem prep_code_194 : constantPrepProgram.code 194 = .natural 7 5 195 :=
  entry_control_code constantPrepFallback 194 (by decide)
theorem prep_code_195 : constantPrepProgram.code 195 = .naturalArithmetic .add 4 21 17 200 :=
  entry_control_code constantPrepFallback 195 (by decide)

@[expose] def prepAfterLog (s : MachineState constantPrepProgram) :
    MachineState constantPrepProgram :=
  { s with
    pc := 200
    reals := Function.update s.reals 13 (s.reals 2)
    naturals := Function.update (Function.update s.naturals 7 5) 4 (s.naturals 21) }

theorem prep_after_log_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState constantPrepProgram)
    (hpc : s.pc = 156) (hs : s.status = .running) (hz : s.naturals 17 = 0) :
    runFrom constantPrepProgram A tape s 4 = prepAfterLog s := by
  apply @entry_state_ext constantPrepFallback
  all_goals simp [runFrom, transition, hpc, hs, hz, prep_code_156, prep_code_157,
    prep_code_194, prep_code_195, prepAfterLog, naturalOperation]

theorem prep_code_226 : constantPrepProgram.code 226 = .jump 227 :=
  entryAtanFive_return_code constantPrepFallback
theorem prep_code_227 : constantPrepProgram.code 227 = .copy 18 2 228 :=
  entry_control_code constantPrepFallback 227 (by decide)
theorem prep_code_228 : constantPrepProgram.code 228 = .natural 7 239 229 :=
  entry_control_code constantPrepFallback 228 (by decide)
theorem prep_code_229 : constantPrepProgram.code 229 = .naturalArithmetic .add 4 21 17 230 :=
  entry_control_code constantPrepFallback 229 (by decide)

@[expose] def prepAfterAtanFive (s : MachineState constantPrepProgram) :
    MachineState constantPrepProgram :=
  { s with
    pc := 230
    reals := Function.update s.reals 18 (s.reals 2)
    naturals := Function.update (Function.update s.naturals 7 239) 4 (s.naturals 21) }

theorem prep_after_atan_five_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState constantPrepProgram)
    (hpc : s.pc = 226) (hs : s.status = .running) (hz : s.naturals 17 = 0) :
    runFrom constantPrepProgram A tape s 4 = prepAfterAtanFive s := by
  apply @entry_state_ext constantPrepFallback
  all_goals simp [runFrom, transition, hpc, hs, hz, prep_code_226, prep_code_227,
    prep_code_228, prep_code_229, prepAfterAtanFive, naturalOperation]



theorem prep_code_256 : constantPrepProgram.code 256 = .jump 257 :=
  entryAtan239_return_code constantPrepFallback
theorem prep_code_257 : constantPrepProgram.code 257 = .copy 19 2 258 :=
  entry_control_code constantPrepFallback 257 (by decide)
theorem prep_code_258 : constantPrepProgram.code 258 = .literal 20 4 259 :=
  entry_control_code constantPrepFallback 258 (by decide)
theorem prep_code_259 : constantPrepProgram.code 259 = .arithmetic .mul 20 20 18 260 :=
  entry_control_code constantPrepFallback 259 (by decide)
theorem prep_code_260 : constantPrepProgram.code 260 = .literal 21 3 261 :=
  entry_control_code constantPrepFallback 260 (by decide)
theorem prep_code_261 : constantPrepProgram.code 261 = .arithmetic .mul 21 21 19 262 :=
  entry_control_code constantPrepFallback 261 (by decide)
theorem prep_code_262 : constantPrepProgram.code 262 = .arithmetic .sub 22 20 21 410 :=
  entry_control_code constantPrepFallback 262 (by decide)

@[expose] noncomputable def prepFinish (s : MachineState constantPrepProgram) (b : ℕ) :
    MachineState constantPrepProgram :=
  let p := roundBits b (16 * realValue (s.reals 18))
  let q := roundBits b (4 * realValue (s.reals 2))
  { s with
    pc := 410
    reals := Function.update (Function.update (Function.update
      (Function.update s.reals 19 (s.reals 2)) 20 p) 21 q) 22
      (roundBits b (realValue p - realValue q)) }

theorem prep_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState constantPrepProgram) (b : ℕ) (hb : 2 ≤ b)
    (hpc : s.pc = 256) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom constantPrepProgram A tape s 7 = prepFinish s b := by
  have hfour : realValue (roundBits b 4) = 4 := by
    convert roundBits_exact_powerTwo b hb 2 using 1 <;> norm_num
  have hsixteen : realValue (roundBits b 16) = 16 := by
    convert roundBits_exact_powerTwo b hb 4 using 1 <;> norm_num
  apply @entry_state_ext constantPrepFallback
  all_goals simp [runFrom, transition, hpc, hs, hp, prepFinish, prep_code_256,
    prep_code_257, prep_code_258, prep_code_259, prep_code_260, prep_code_261,
    prep_code_262, prep_real_constant_3, prep_real_constant_4, hfour, hsixteen, realOperation]


theorem prep_finish_value (s : MachineState constantPrepProgram)
    (b : ℕ) (hb : 2 ≤ b) (J : ℕ)
    (h5 : realValue (s.reals 18) = samplerAtanReciprocal b J 5)
    (h239 : realValue (s.reals 2) = samplerAtanReciprocal b J 239) :
    realValue ((prepFinish s b).reals 22) = samplerRoundedPi b J := by
  have h16 := qrRoundReal_scaled_stored b hb (samplerAtanReciprocal b J 5)
    (samplerAtanReciprocal_stored b hb J 5) 4
  have h4 := qrRoundReal_scaled_stored b hb (samplerAtanReciprocal b J 239)
    (samplerAtanReciprocal_stored b hb J 239) 2
  norm_num only [zpow_ofNat, pow_succ, pow_zero, mul_one] at h16 h4
  change qrRoundReal b
    (qrRoundReal b (16 * realValue (s.reals 18)) -
      qrRoundReal b (4 * realValue (s.reals 2))) = _
  rw [h5, h239]
  rw [show qrRoundReal b (16 * samplerAtanReciprocal b J 5) =
    16 * samplerAtanReciprocal b J 5 by simpa only [mul_comm] using h16]
  rw [show qrRoundReal b (4 * samplerAtanReciprocal b J 239) =
    4 * samplerAtanReciprocal b J 239 by simpa only [mul_comm] using h4]
  rfl



theorem constant_prep_evaluate {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState constantPrepProgram) (b J : ℕ) (hb : 2 ≤ b) (hJ32 : 32 ≤ J)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 21 = J)
    (hscaled : roundingUnit b * ((J : ℝ)+1)^2 ≤ 1/(2 : ℝ)^60) :
    let final := runFrom constantPrepProgram A tape s (33*J+61)
    final.pc = 410 ∧ final.status = .running ∧
      final.precision = some b ∧ final.memory = s.memory ∧
      final.usedBits = s.usedBits ∧
      realValue (final.reals 13) = samplerReducedLog b J 2 ∧
      realValue (final.reals 22) = samplerRoundedPi b J := by
  have htwo : realValue (roundBits b 2) = 2 := by
    simpa only [zpow_one] using roundBits_exact_powerTwo b hb 1
  let p := prepInitialize s b
  have pJ : p.naturals 4 = J := by simpa [p, prepInitialize] using hJ
  have pV : realValue (p.reals 5) = 2 := by simp [p, prepInitialize, htwo]
  have pl := entry_logV_call constantPrepFallback A tape p b J hb 2
    rfl hs hp pJ pV (by norm_num) (by norm_num) hscaled
  let f := runFrom constantPrepProgram A tape p (11*J+15)
  have fpc : f.pc = 156 := pl.2.1
  have fs : f.status = .running := pl.1.status
  have fp : f.precision = some b := pl.1.precision.trans hp
  have fzero : f.naturals 17 = 0 := by
    have hf := pl.1.naturals 17 (by decide)
    exact hf
  have fJ : f.naturals 21 = J := by
    have hf := pl.1.naturals 21 (by decide)
    exact hf.trans hJ
  let q := prepAfterLog f
  have qJ : q.naturals 4 = J := by simpa [q, prepAfterLog] using fJ
  have qD : q.naturals 7 = 5 := by simp [q, prepAfterLog]
  have qL : realValue (q.reals 13) = samplerReducedLog b J 2 := by
    simpa [q, prepAfterLog, f, constantPrepProgram] using pl.2.2
  have qa := entry_atanFive_call constantPrepFallback A tape q b J hb hJ32
    rfl fs fp qJ qD hscaled
  let g := runFrom constantPrepProgram A tape q (11*J+14)
  have gpc : g.pc = 226 := qa.2.1
  have gs : g.status = .running := qa.1.status
  have gp : g.precision = some b := qa.1.precision.trans fp
  have gzero : g.naturals 17 = 0 :=
    (qa.1.naturals 17 (by decide)).trans fzero
  have gJ : g.naturals 21 = J :=
    (qa.1.naturals 21 (by decide)).trans fJ
  have gL : realValue (g.reals 13) = samplerReducedLog b J 2 :=
    (congrArg realValue (qa.1.reals 13 (by decide))).trans qL
  let r := prepAfterAtanFive g
  have rJ : r.naturals 4 = J := by simpa [r, prepAfterAtanFive] using gJ
  have rD : r.naturals 7 = 239 := by simp [r, prepAfterAtanFive]
  have rFive : realValue (r.reals 18) = samplerAtanReciprocal b J 5 := by
    simpa [r, prepAfterAtanFive, g, constantPrepProgram] using qa.2.2
  have ra := entry_atan239_call constantPrepFallback A tape r b J hb hJ32
    rfl gs gp rJ rD hscaled
  let h := runFrom constantPrepProgram A tape r (11*J+14)
  have hpc' : h.pc = 256 := ra.2.1
  have hstatus : h.status = .running := ra.1.status
  have hprecision : h.precision = some b := ra.1.precision.trans gp
  have hFive : realValue (h.reals 18) = samplerAtanReciprocal b J 5 :=
    (congrArg realValue (ra.1.reals 18 (by decide))).trans rFive
  have hL : realValue (h.reals 13) = samplerReducedLog b J 2 :=
    (congrArg realValue (ra.1.reals 13 (by decide))).trans gL
  have hpi := prep_finish_value h b hb J hFive ra.2.2
  have hm : h.memory = s.memory := ra.1.memory.trans (qa.1.memory.trans pl.1.memory)
  have hu : h.usedBits = s.usedBits := ra.1.usedBits.trans (qa.1.usedBits.trans pl.1.usedBits)
  change (runFrom constantPrepProgram A tape s (33*J+61)).pc = 410 ∧ _
  rw [show 33*J+61 = 3+((11*J+15)+(4+((11*J+14)+(4+((11*J+14)+7))))) by omega,
    runFrom_add, prep_initialize_steps A tape s b hpc hs hp, runFrom_add,
    runFrom_add, prep_after_log_steps A tape f fpc fs fzero, runFrom_add,
    runFrom_add, prep_after_atan_five_steps A tape g gpc gs gzero, runFrom_add,
    prep_finish_steps A tape h b hb hpc' hstatus hprecision]
  exact ⟨rfl, hstatus, hprecision, hm, hu, hL, hpi⟩


theorem constant_prep_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState constantPrepProgram) (b J : ℕ) (hb : 2 ≤ b) (hJ32 : 32 ≤ J)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 21 = J)
    (hscaled : roundingUnit b * ((J : ℝ)+1)^2 ≤ 1/(2 : ℝ)^60) :
    ∀ i < 33*J+61, (runFrom constantPrepProgram A tape s i).pc ≠ 410 := by
  have he := constant_prep_evaluate A tape s b J hb hJ32 hpc hs hp hJ hscaled
  have hc : constantPrepProgram.code 410 = .halt 0 :=
    entry_control_code constantPrepFallback 410 (by decide)
  exact runFrom_prefix_avoids_halt A tape s (33*J+61) he.2.1 410 0 hc

theorem constant_prep_steps_bound (J : ℕ) : 33*J+61 ≤ 64*(J+1) := by omega

end SchurFormal.SamplerEntryVM
