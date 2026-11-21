module

public import Schur.FiniteBlockExecution
public import Schur.SamplerOddValues
public import Schur.SamplerRoundedPi

/-! A complete fixed reciprocal-arctangent program. It casts its native denominator, forms the rounded reciprocal and ratio, and links the checked alternating odd-series loop. -/

public section
namespace SchurFormal.SamplerAtanVM
open SchurFormal.Operational SchurFormal.SamplerOddVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

@[expose] def atanShape : ProgramShape := ⟨8, 8, 26, 3⟩
instance atanShape_realRegisters : NeZero atanShape.realRegisters := ⟨by decide⟩
instance atanShape_literals : NeZero atanShape.literals := ⟨by decide⟩

@[expose] def atanConstants (i : Fin 3) : ℚ := i.val
@[expose] def atanOddBlock : FiniteBlock atanShape where
  source := oddProgram
  reals := labelOffset 0 (by decide)
  naturals := Function.Embedding.refl _
  labels := labelOffset 6 (by decide)
  literals := labelOffset 0 (by decide)
  returnLabel := 17
  returnBase := 0
  returnCode := rfl
  continuation := 24

@[expose] def atanFallback (pc : Fin 27) : ShapeCode atanShape :=
  match pc.val with
  | 0 => .literal 6 1 1
  | 1 => .castNatural 7 7 2
  | 2 => .arithmetic .div 0 6 7 3
  | 3 => .arithmetic .mul 1 0 0 4
  | 4 => .natural 9 1 5
  | 5 => .jump 6
  | 24 => .jump 26
  | _ => .halt 0

@[expose] def atanProgram : Program :=
  linkedProgram atanShape atanConstants atanFallback [atanOddBlock]

instance atanProgram_realRegisters : NeZero atanProgram.realRegisters := ⟨by decide⟩
instance atanProgram_literals : NeZero atanProgram.literals := ⟨by decide⟩

theorem atan_constants_match (i : Fin oddProgram.literals) :
    atanConstants (atanOddBlock.literals i) = oddProgram.constants i := by
  fin_cases i
  rfl

@[expose] def atanEmbedding : SubroutineEmbedding oddProgram atanProgram :=
  finiteBlockEmbedding (s := atanShape) atanConstants atanFallback [] [] atanOddBlock
    (by intro i; exact atan_constants_match i) (by simp)

theorem atan_code_outside (pc : Fin 27) (hpc : pc.val < 6 ∨ 24 ≤ pc.val) :
    atanProgram.code pc = atanFallback pc := by
  have hn : ∀ i, atanOddBlock.labels i ≠ pc := by
    intro i he
    have hv := congrArg Fin.val he
    change 6 + i.val = pc.val at hv
    have hi : i.val < 18 := i.isLt
    omega
  simp only [atanProgram, linkedProgram, linkedCode, blockCodeAt_none _ _ hn,
    Option.getD_none]

theorem atan_state_ext {s t : MachineState atanProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def atanPrefix (s : MachineState atanProgram) (b : ℕ) :
    MachineState atanProgram :=
  let one := roundBits b 1
  let den := roundBits b ((s.naturals 7 : ℕ) : ℝ)
  let w := roundBits b (realValue one / realValue den)
  let ratio := roundBits b (realValue w * realValue w)
  { s with
    pc := 6
    reals := Function.update (Function.update (Function.update
      (Function.update s.reals 6 one) 7 den) 0 w) 1 ratio
    naturals := Function.update s.naturals 9 1 }

theorem atan_prefix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState atanProgram) (b : ℕ) (hpc : s.pc = 0)
    (hs : s.status = .running) (hp : s.precision = some b)
    (hden : realValue (roundBits b ((s.naturals 7 : ℕ) : ℝ)) ≠ 0) :
    runFrom atanProgram A tape s 6 = atanPrefix s b := by
  have h0 := atan_code_outside 0 (Or.inl (by decide))
  have h1 := atan_code_outside 1 (Or.inl (by decide))
  have h2 := atan_code_outside 2 (Or.inl (by decide))
  have h3 := atan_code_outside 3 (Or.inl (by decide))
  have h4 := atan_code_outside 4 (Or.inl (by decide))
  have h5 := atan_code_outside 5 (Or.inl (by decide))
  have hc1 : (atanProgram.constants 1 : ℝ) = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have hd : atanProgram.realRegisters = 8 := rfl
  simp only [atanFallback] at h0 h1 h2 h3 h4 h5
  apply atan_state_ext
  all_goals simp [runFrom, transition, hpc, hs, hp, h0, h1, h2, h3, h4, h5,
    hc1, hd, realOperation, atanPrefix, hden]



theorem atan_code_return : atanProgram.code 23 = .jump 24 := by
  exact linkedCode_return atanFallback [] [] atanOddBlock (by simp)

@[expose] def atanFinish (s : MachineState atanProgram) : MachineState atanProgram :=
  { s with pc := 26 }

theorem atan_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState atanProgram) (hpc : s.pc = 23)
    (hs : s.status = .running) :
    runFrom atanProgram A tape s 2 = atanFinish s := by
  have h24 := atan_code_outside 24 (Or.inr (by decide))
  simp only [atanFallback] at h24
  apply atan_state_ext
  all_goals simp [runFrom, transition, hpc, hs, atan_code_return, h24, atanFinish]

end SchurFormal.SamplerAtanVM
