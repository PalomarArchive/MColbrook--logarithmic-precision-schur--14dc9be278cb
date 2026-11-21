module

public import Schur.SamplerConstantPrep
public import Schur.SamplerEntryPairCall

/-! Physical two-word prefix of the cached Gaussian entry program. -/

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational SchurFormal.RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem cached_code_0 : cachedEntryProgram.code 0 = .natural 17 0 1 :=
  entry_control_code cachedEntryFallback 0 (by decide)

theorem cached_code_1 : cachedEntryProgram.code 1 = .natural 16 1 2 :=
  entry_control_code cachedEntryFallback 1 (by decide)

theorem cached_code_2 : cachedEntryProgram.code 2 = .natural 23 0 3 :=
  entry_control_code cachedEntryFallback 2 (by decide)

theorem cached_code_3 : cachedEntryProgram.code 3 = .literal 26 0 4 :=
  entry_control_code cachedEntryFallback 3 (by decide)

theorem cached_code_4 : cachedEntryProgram.code 4 = .literal 27 0 5 :=
  entry_control_code cachedEntryFallback 4 (by decide)

theorem cached_code_5 : cachedEntryProgram.code 5 = .naturalArithmetic .add 3 20 17 10 :=
  entry_control_code cachedEntryFallback 5 (by decide)

theorem cached_code_49 : cachedEntryProgram.code 49 = .jump 50 :=
  entryWords_return_code cachedEntryFallback

theorem cached_code_50 : cachedEntryProgram.code 50 = .copy 8 2 51 :=
  entry_control_code cachedEntryFallback 50 (by decide)

theorem cached_code_51 : cachedEntryProgram.code 51 = .copy 9 3 52 :=
  entry_control_code cachedEntryFallback 51 (by decide)

theorem cached_code_52 : cachedEntryProgram.code 52 = .naturalArithmetic .add 18 11 17 53 :=
  entry_control_code cachedEntryFallback 52 (by decide)

theorem cached_code_53 : cachedEntryProgram.code 53 = .naturalArithmetic .add 19 12 17 54 :=
  entry_control_code cachedEntryFallback 53 (by decide)

theorem cached_code_54 : cachedEntryProgram.code 54 = .naturalArithmetic .add 3 20 17 60 :=
  entry_control_code cachedEntryFallback 54 (by decide)

theorem cached_real_constant_0 : ((cachedEntryProgram.constants 0) : ℝ) = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num

@[expose] noncomputable def cachedInitialize (s : MachineState cachedEntryProgram) (b : ℕ) :
    MachineState cachedEntryProgram :=
  { s with
    pc := 10
    reals := Function.update (Function.update s.reals 26 (roundBits b 0)) 27 (roundBits b 0)
    naturals := Function.update (Function.update (Function.update
      (Function.update s.naturals 17 0) 16 1) 23 0) 3 (s.naturals 20) }

theorem cached_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom cachedEntryProgram A tape s 6 = cachedInitialize s b := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hp, cached_code_0, cached_code_1,
    cached_code_2, cached_code_3, cached_code_4, cached_code_5, cached_real_constant_0,
    cachedInitialize, naturalOperation]

@[expose] def cachedAfterWords (s : MachineState cachedEntryProgram) :
    MachineState cachedEntryProgram :=
  { s with
    pc := 60
    reals := Function.update (Function.update s.reals 8 (s.reals 2)) 9 (s.reals 3)
    naturals := Function.update (Function.update
      (Function.update s.naturals 18 (s.naturals 11)) 19 (s.naturals 12)) 3 (s.naturals 20) }

theorem cached_after_words_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram)
    (hpc : s.pc = 49) (hs : s.status = .running) (hz : s.naturals 17 = 0) :
    runFrom cachedEntryProgram A tape s 6 = cachedAfterWords s := by
  apply @entry_state_ext cachedEntryFallback
  all_goals simp [runFrom, transition, hpc, hs, hz, cached_code_49, cached_code_50,
    cached_code_51, cached_code_52, cached_code_53, cached_code_54,
    cachedAfterWords, naturalOperation]



theorem cached_word_prefix {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState cachedEntryProgram) (start m b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 20 = m) (hused : s.usedBits = start)
    (hcap : start+2*m ≤ cap) (hb : 2 ≤ b) (hmb : m ≤ b) :
    let t := runFrom cachedEntryProgram A tape s (10*m+41)
    t.pc = 60 ∧ t.status = .running ∧ t.usedBits = start+2*m ∧
      t.precision = some b ∧ t.memory = s.memory ∧
      t.naturals 18 = readWord tape start m ∧
      t.naturals 19 = readWord tape (start+m) m ∧
      realValue (t.reals 8) = (readWord tape start m : ℝ)/(2 : ℝ)^m ∧
      realValue (t.reals 9) = (readWord tape (start+m) m : ℝ)/(2 : ℝ)^m ∧
      t.naturals 3 = m ∧ t.naturals 17 = 0 ∧ t.naturals 16 = 1 ∧
      t.naturals 23 = 0 ∧
      t.naturals 20 = s.naturals 20 ∧ t.naturals 21 = s.naturals 21 ∧
      t.naturals 22 = s.naturals 22 ∧ t.reals 13 = s.reals 13 ∧
      t.reals 22 = s.reals 22 ∧ realValue (t.reals 26) = 0 ∧ realValue (t.reals 27) = 0 := by
  let p := cachedInitialize s b
  have pm : p.naturals 3 = m := by simpa [p, cachedInitialize] using hm
  have he := entry_pair_call cachedEntryFallback A tape p start m b
    rfl hs pm hused hcap hb hmb hp
  dsimp only at he
  obtain ⟨fpc, fs, fb, fp, fmem, fw1, fw2, fv1, fv2, fr, fn⟩ := he
  let f := runFrom cachedEntryProgram A tape p (10*m+29)
  have hz : f.naturals 17 = 0 := by
    have h := fn 17 (by decide)
    simpa [f, cachedEntryProgram, p, cachedInitialize] using h
  have h16 : (cachedAfterWords f).naturals 16 = 1 := by
    have h := fn 16 (by decide)
    simpa [cachedAfterWords, f, cachedEntryProgram, p, cachedInitialize] using h
  have h23 : (cachedAfterWords f).naturals 23 = 0 := by
    have h := fn 23 (by decide)
    simpa [cachedAfterWords, f, cachedEntryProgram, p, cachedInitialize] using h
  have h20 : (cachedAfterWords f).naturals 20 = s.naturals 20 := by
    have h := fn 20 (by decide)
    simpa [cachedAfterWords, f, cachedEntryProgram, p, cachedInitialize] using h
  have h21 : (cachedAfterWords f).naturals 21 = s.naturals 21 := by
    have h := fn 21 (by decide)
    simpa [cachedAfterWords, f, cachedEntryProgram, p, cachedInitialize] using h
  have h22 : (cachedAfterWords f).naturals 22 = s.naturals 22 := by
    have h := fn 22 (by decide)
    simpa [cachedAfterWords, f, cachedEntryProgram, p, cachedInitialize] using h
  have h13 : (cachedAfterWords f).reals 13 = s.reals 13 := by
    have h := fr 13 (by decide)
    simpa [cachedAfterWords, f, cachedEntryProgram, p, cachedInitialize] using h
  have hpi : (cachedAfterWords f).reals 22 = s.reals 22 := by
    have h := fr 22 (by decide)
    simpa [cachedAfterWords, f, cachedEntryProgram, p, cachedInitialize] using h
  have hzero : realValue (roundBits b 0) = 0 := by
    simp [roundBits, realValue, floatZero]
  have h26 : realValue ((cachedAfterWords f).reals 26) = 0 := by
    have h := congrArg realValue (fr 26 (by decide))
    simpa [cachedAfterWords, f, cachedEntryProgram, p, cachedInitialize, hzero] using h
  have h27 : realValue ((cachedAfterWords f).reals 27) = 0 := by
    have h := congrArg realValue (fr 27 (by decide))
    simpa [cachedAfterWords, f, cachedEntryProgram, p, cachedInitialize, hzero] using h
  have h8 : realValue ((cachedAfterWords f).reals 8) =
      (readWord tape start m : ℝ)/(2 : ℝ)^m := by
    simpa [cachedAfterWords, f, cachedEntryProgram] using fv1
  have h9 : realValue ((cachedAfterWords f).reals 9) =
      (readWord tape (start+m) m : ℝ)/(2 : ℝ)^m := by
    simpa [cachedAfterWords, f, cachedEntryProgram] using fv2
  have h18 : (cachedAfterWords f).naturals 18 = readWord tape start m := by
    simpa [cachedAfterWords, f, cachedEntryProgram] using fw1
  have h19 : (cachedAfterWords f).naturals 19 = readWord tape (start+m) m := by
    simpa [cachedAfterWords, f, cachedEntryProgram] using fw2
  have h3 : (cachedAfterWords f).naturals 3 = m := h20.trans hm
  have h17 : (cachedAfterWords f).naturals 17 = 0 := hz
  change (runFrom cachedEntryProgram A tape s (10*m+41)).pc = 60 ∧ _
  rw [show 10*m+41 = 6+((10*m+29)+6) by omega, runFrom_add,
    cached_initialize_steps A tape s b hpc hs hp, runFrom_add,
    cached_after_words_steps A tape f fpc fs hz]
  exact ⟨rfl, fs, fb, fp, fmem, h18, h19, h8, h9, h3, h17, h16, h23,
    h20, h21, h22, h13, hpi, h26, h27⟩

end SchurFormal.SamplerEntryVM
