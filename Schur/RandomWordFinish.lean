module

public import Schur.RandomWordLoop

public section
namespace SchurFormal.RandomWordVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def wordFinish (s : MachineState wordProgram) (b w p : ℕ) :
    MachineState wordProgram :=
  { s with
    pc := 15
    reals := Function.update (Function.update (Function.update s.reals
      0 (roundBits b (w : ℝ))) 1 (roundBits b (p : ℝ)))
      0 (roundBits b (realValue (roundBits b (w : ℝ)) /
        realValue (roundBits b (p : ℝ)))) }

theorem word_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (m b w p : ℕ)
    (h : WordReady s m m w p) (hb : s.precision = some b)
    (hp : realValue (roundBits b (p : ℝ)) ≠ 0) :
    runFrom wordProgram A tape s 4 = wordFinish s b w p := by
  apply word_state_ext
  all_goals simp [runFrom, transition, wordProgram, realOperation,
    h.pc, h.status, h.width, h.index, h.word, h.power, hb, hp, wordFinish]

theorem roundBits_power_nat (b m : ℕ) (hb : 2 ≤ b) :
    realValue (roundBits b ((2 ^ m : ℕ) : ℝ)) = (2 : ℝ) ^ m := by
  simpa only [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using
    roundBits_exact_powerTwo b hb (m : ℤ)

theorem word_finish_value {cap : ℕ} (tape : FairBitTape cap) (start m b : ℕ)
    (hb : 2 ≤ b) (hmb : m ≤ b) (s : MachineState wordProgram) :
    realValue ((wordFinish s b (readWord tape start m) (2 ^ m)).reals 0) =
      (readWord tape start m : ℝ) / (2 : ℝ) ^ m := by
  have hw : (readWord tape start m : ℤ).natAbs < 2 ^ b := by
    simpa only [Int.natAbs_natCast] using (readWord_lt tape start m).trans_le
      (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hmb)
  have hw' : realValue (roundBits b (readWord tape start m : ℝ)) =
      (readWord tape start m : ℝ) := by
    simpa only [Int.cast_natCast] using
      roundBits_exact_integer b hb (readWord tape start m : ℤ) hw
  change realValue (roundBits b
    (realValue (roundBits b (readWord tape start m : ℝ)) /
      realValue (roundBits b ((2 ^ m : ℕ) : ℝ)))) = _
  rw [hw', roundBits_power_nat b m hb]
  exact roundBits_exact_uniform b m hb hmb ⟨readWord tape start m, readWord_lt tape start m⟩

@[expose] noncomputable def wordSampleReturn {cap : ℕ} (tape : FairBitTape cap)
    (start m b : ℕ) (s : MachineState wordProgram) : MachineState wordProgram :=
  wordFinish (wordAfter tape start (wordInitialize s) m) b (readWord tape start m) (2 ^ m)

theorem word_sample_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (start m b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hm : s.naturals 3 = m)
    (hused : s.usedBits = start) (hcap : start + m ≤ cap)
    (hb : 2 ≤ b) (hprec : s.precision = some b) :
    runFrom wordProgram A tape s (5 * m + 10) = wordSampleReturn tape start m b s := by
  have hi := word_initialize_ready s m hs hm
  have hl := wordAfter_steps A tape start m (wordInitialize s) hi hused hcap m (le_refl _)
  have hr := wordAfter_ready tape start m (wordInitialize s) hi m
  have hf := (wordAfter_frame tape start (wordInitialize s) m).2.2.1
  have hprec' : (wordAfter tape start (wordInitialize s) m).precision = some b := by
    rw [hf]
    exact hprec
  have hp : realValue (roundBits b ((2 ^ m : ℕ) : ℝ)) ≠ 0 := by
    rw [roundBits_power_nat b m hb]
    positivity
  rw [show 5 * m + 10 = 6 + 5 * m + 4 by omega, runFrom_add, runFrom_add,
    word_initialize_steps A tape s hpc hs, hl,
    word_finish_steps A tape _ m b _ _ hr hprec' hp]
  rfl


theorem word_sample_return_status {cap : ℕ} (tape : FairBitTape cap)
    (start m b : ℕ) (s : MachineState wordProgram)
    (hs : s.status = .running) (hm : s.naturals 3 = m) :
    (wordSampleReturn tape start m b s).status = .running := by
  exact (wordAfter_ready tape start m (wordInitialize s)
    (word_initialize_ready s m hs hm) m).status

theorem word_sample_return_used {cap : ℕ} (tape : FairBitTape cap)
    (start m b : ℕ) (s : MachineState wordProgram) (hu : s.usedBits = start) :
    (wordSampleReturn tape start m b s).usedBits = start + m := by
  exact wordAfter_used tape start (wordInitialize s) hu m

theorem word_sample_uniform {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (start m b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hm : s.naturals 3 = m)
    (hused : s.usedBits = start) (hcap : start + m ≤ cap)
    (hb : 2 ≤ b) (hmb : m ≤ b) (hprec : s.precision = some b) :
    realValue ((runFrom wordProgram A tape s (5 * m + 10)).reals 0) =
      ((wordOfBits (segmentTape tape start m)).val : ℝ) / (2 : ℝ) ^ m := by
  rw [word_sample_return_steps A tape s start m b hpc hs hm hused hcap hb hprec]
  change realValue ((wordFinish (wordAfter tape start (wordInitialize s) m)
    b (readWord tape start m) (2 ^ m)).reals 0) = _
  rw [word_finish_value tape start m b hb hmb, segment_word]

theorem word_sample_prefix_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (start m b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hm : s.naturals 3 = m)
    (hused : s.usedBits = start) (hcap : start + m ≤ cap)
    (hb : 2 ≤ b) (hprec : s.precision = some b) :
    ∀ i < 5 * m + 10, (runFrom wordProgram A tape s i).pc ≠ 15 := by
  have hr : (runFrom wordProgram A tape s (5 * m + 10)).status = .running := by
    rw [word_sample_return_steps A tape s start m b hpc hs hm hused hcap hb hprec]
    exact word_sample_return_status tape start m b s hs hm
  exact runFrom_prefix_avoids_halt A tape s (5 * m + 10) hr 15 5 rfl

end SchurFormal.RandomWordVM
