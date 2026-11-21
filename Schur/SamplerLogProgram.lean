module

public import Schur.FiniteBlockExecution
public import Schur.SamplerOddValues
public import Schur.SamplerReducedLog

/-! A complete fixed reduced-logarithm program. It forms the actual rounded
argument and ratio, links the checked odd-series loop, and doubles its sum. -/

public section
namespace SchurFormal.SamplerLogVM
open SchurFormal.Operational SchurFormal.SamplerOddVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

@[expose] def logShape : ProgramShape := ⟨8, 8, 26, 3⟩
instance logShape_realRegisters : NeZero logShape.realRegisters := ⟨by decide⟩
instance logShape_literals : NeZero logShape.literals := ⟨by decide⟩

@[expose] def logConstants (i : Fin 3) : ℚ := i.val
@[expose] def logOddBlock : FiniteBlock logShape where
  source := oddProgram
  reals := labelOffset 0 (by decide)
  naturals := Function.Embedding.refl _
  labels := labelOffset 6 (by decide)
  literals := labelOffset 0 (by decide)
  returnLabel := 17
  returnBase := 0
  returnCode := rfl
  continuation := 24

@[expose] def logFallback (pc : Fin 27) : ShapeCode logShape :=
  match pc.val with
  | 0 => .literal 6 1 1
  | 1 => .arithmetic .sub 0 5 6 2
  | 2 => .arithmetic .add 7 5 6 3
  | 3 => .arithmetic .div 0 0 7 4
  | 4 => .arithmetic .mul 1 0 0 5
  | 5 => .natural 9 0 6
  | 24 => .literal 6 2 25
  | 25 => .arithmetic .mul 2 6 2 26
  | _ => .halt 0

@[expose] def logProgram : Program :=
  linkedProgram logShape logConstants logFallback [logOddBlock]

instance logProgram_realRegisters : NeZero logProgram.realRegisters := ⟨by decide⟩
instance logProgram_literals : NeZero logProgram.literals := ⟨by decide⟩

theorem log_constants_match (i : Fin oddProgram.literals) :
    logConstants (logOddBlock.literals i) = oddProgram.constants i := by
  fin_cases i
  rfl

@[expose] def logEmbedding : SubroutineEmbedding oddProgram logProgram :=
  finiteBlockEmbedding (s := logShape) logConstants logFallback [] [] logOddBlock
    (by intro i; exact log_constants_match i) (by simp)

theorem log_code_outside (pc : Fin 27) (hpc : pc.val < 6 ∨ 24 ≤ pc.val) :
    logProgram.code pc = logFallback pc := by
  have hn : ∀ i, logOddBlock.labels i ≠ pc := by
    intro i he
    have hv := congrArg Fin.val he
    change 6 + i.val = pc.val at hv
    have hi : i.val < 18 := i.isLt
    omega
  simp only [logProgram, linkedProgram, linkedCode, blockCodeAt_none _ _ hn,
    Option.getD_none]

theorem log_state_ext {s t : MachineState logProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def logPrefix (s : MachineState logProgram) (b : ℕ) :
    MachineState logProgram :=
  let one := roundBits b 1
  let num := roundBits b (realValue (s.reals 5) - realValue one)
  let den := roundBits b (realValue (s.reals 5) + realValue one)
  let w := roundBits b (realValue num / realValue den)
  let ratio := roundBits b (realValue w * realValue w)
  { s with
    pc := 6
    reals := Function.update (Function.update (Function.update
      (Function.update s.reals 6 one) 7 den) 0 w) 1 ratio
    naturals := Function.update s.naturals 9 0 }

theorem log_prefix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState logProgram) (b : ℕ) (hpc : s.pc = 0)
    (hs : s.status = .running) (hp : s.precision = some b)
    (hden : realValue (roundBits b (realValue (s.reals 5) +
      realValue (roundBits b 1))) ≠ 0) :
    runFrom logProgram A tape s 6 = logPrefix s b := by
  have h0 := log_code_outside 0 (Or.inl (by decide))
  have h1 := log_code_outside 1 (Or.inl (by decide))
  have h2 := log_code_outside 2 (Or.inl (by decide))
  have h3 := log_code_outside 3 (Or.inl (by decide))
  have h4 := log_code_outside 4 (Or.inl (by decide))
  have h5 := log_code_outside 5 (Or.inl (by decide))
  have hc1 : (logProgram.constants 1 : ℝ) = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have hd : logProgram.realRegisters = 8 := rfl
  simp only [logFallback] at h0 h1 h2 h3 h4 h5
  apply log_state_ext
  all_goals simp [runFrom, transition, hpc, hs, hp, h0, h1, h2, h3, h4, h5,
    hc1, hd, realOperation, logPrefix, hden]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all


theorem log_code_return : logProgram.code 23 = .jump 24 := by
  exact linkedCode_return logFallback [] [] logOddBlock (by simp)

@[expose] noncomputable def logFinish (s : MachineState logProgram) (b : ℕ) :
    MachineState logProgram :=
  let two := roundBits b 2
  { s with
    pc := 26
    reals := Function.update (Function.update s.reals 6 two) 2
      (roundBits b (realValue two * realValue (s.reals 2))) }

theorem log_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState logProgram) (b : ℕ) (hpc : s.pc = 23)
    (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom logProgram A tape s 3 = logFinish s b := by
  have h24 := log_code_outside 24 (Or.inr (by decide))
  have h25 := log_code_outside 25 (Or.inr (by decide))
  have hc2 : (logProgram.constants 2 : ℝ) = 2 := by
    change ((2 : ℚ) : ℝ) = 2
    norm_num
  simp only [logFallback] at h24 h25
  apply log_state_ext
  all_goals simp [runFrom, transition, hpc, hs, hp, log_code_return, h24, h25,
    hc2, realOperation, logFinish]


end SchurFormal.SamplerLogVM
