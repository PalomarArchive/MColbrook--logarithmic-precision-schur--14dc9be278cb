module

public import Schur.FiniteBlockExecution
public import Schur.SamplerTaylorValues
public import Schur.SamplerTrigKernel

/-! A complete fixed sine/cosine Taylor program. It forms the rounded ratio, chooses the initial term and executes the checked cached Taylor loop. -/

public section
namespace SchurFormal.SamplerTrigVM
open SchurFormal.Operational SchurFormal.SamplerTaylorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

@[expose] def trigShape : ProgramShape := ⟨8, 8, 28, 3⟩
instance trigShape_realRegisters : NeZero trigShape.realRegisters := ⟨by decide⟩
instance trigShape_literals : NeZero trigShape.literals := ⟨by decide⟩

@[expose] def trigConstants (i : Fin 3) : ℚ := i.val
@[expose] def trigTaylorBlock : FiniteBlock trigShape where
  source := taylorProgram
  reals := labelOffset 0 (by decide)
  naturals := Function.Embedding.refl _
  labels := labelOffset 8 (by decide)
  literals := labelOffset 0 (by decide)
  returnLabel := 17
  returnBase := 0
  returnCode := rfl
  continuation := 26

@[expose] def trigFallback (pc : Fin 29) : ShapeCode trigShape :=
  match pc.val with
  | 0 => .natural 5 1 1
  | 1 => .naturalArithmetic .sub 4 4 5 2
  | 2 => .arithmetic .mul 1 6 6 3
  | 3 => .natural 10 0 4
  | 4 => .naturalEqual 7 10 5 6
  | 5 => .literal 0 1 7
  | 6 => .copy 0 6 7
  | 7 => .jump 8
  | 26 => .jump 28
  | _ => .halt 0

@[expose] def trigProgram : Program :=
  linkedProgram trigShape trigConstants trigFallback [trigTaylorBlock]

instance trigProgram_realRegisters : NeZero trigProgram.realRegisters := ⟨by decide⟩
instance trigProgram_literals : NeZero trigProgram.literals := ⟨by decide⟩

theorem trig_constants_match (i : Fin taylorProgram.literals) :
    trigConstants (trigTaylorBlock.literals i) = taylorProgram.constants i := by
  fin_cases i
  rfl

@[expose] def trigEmbedding : SubroutineEmbedding taylorProgram trigProgram :=
  finiteBlockEmbedding (s := trigShape) trigConstants trigFallback [] [] trigTaylorBlock
    (by intro i; exact trig_constants_match i) (by simp)

theorem trig_code_outside (pc : Fin 29) (hpc : pc.val < 8 ∨ 26 ≤ pc.val) :
    trigProgram.code pc = trigFallback pc := by
  have hn : ∀ i, trigTaylorBlock.labels i ≠ pc := by
    intro i he
    have hv := congrArg Fin.val he
    change 8 + i.val = pc.val at hv
    have hi : i.val < 18 := i.isLt
    omega
  simp only [trigProgram, linkedProgram, linkedCode, blockCodeAt_none _ _ hn,
    Option.getD_none]

theorem trig_state_ext {s t : MachineState trigProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def trigPrefix (s : MachineState trigProgram) (b : ℕ) :
    MachineState trigProgram :=
  let term := if s.naturals 7 = 0 then roundBits b 1 else s.reals 6
  let ratio := roundBits b (realValue (s.reals 6) * realValue (s.reals 6))
  { s with
    pc := 8
    reals := Function.update (Function.update s.reals 1 ratio) 0 term
    naturals := Function.update (Function.update
      (Function.update s.naturals 5 1) 4 (s.naturals 4 - 1)) 10 0 }

theorem trig_prefix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState trigProgram) (b : ℕ) (hpc : s.pc = 0)
    (hs : s.status = .running) (hp : s.precision = some b)
    : runFrom trigProgram A tape s 7 = trigPrefix s b := by
  have h0 := trig_code_outside 0 (Or.inl (by decide))
  have h1 := trig_code_outside 1 (Or.inl (by decide))
  have h2 := trig_code_outside 2 (Or.inl (by decide))
  have h3 := trig_code_outside 3 (Or.inl (by decide))
  have h4 := trig_code_outside 4 (Or.inl (by decide))
  have h5 := trig_code_outside 5 (Or.inl (by decide))
  have h6 := trig_code_outside 6 (Or.inl (by decide))
  have h7 := trig_code_outside 7 (Or.inl (by decide))
  have hc1 : (trigProgram.constants 1 : ℝ) = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have hd : trigProgram.realRegisters = 8 := rfl
  simp only [trigFallback] at h0 h1 h2 h3 h4 h5 h6 h7
  by_cases ho : s.naturals 7 = 0
  all_goals
    apply trig_state_ext
    all_goals simp [runFrom, transition, hpc, hs, hp, h0, h1, h2, h3, h4, h5, h6, h7,
      hc1, hd, realOperation, naturalOperation, trigPrefix, ho]



theorem trig_code_return : trigProgram.code 25 = .jump 26 := by
  exact linkedCode_return trigFallback [] [] trigTaylorBlock (by simp)

@[expose] def trigFinish (s : MachineState trigProgram) : MachineState trigProgram :=
  { s with pc := 28 }

theorem trig_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState trigProgram) (hpc : s.pc = 25)
    (hs : s.status = .running) :
    runFrom trigProgram A tape s 2 = trigFinish s := by
  have h26 := trig_code_outside 26 (Or.inr (by decide))
  simp only [trigFallback] at h26
  apply trig_state_ext
  all_goals simp [runFrom, transition, hpc, hs, trig_code_return, h26, trigFinish]

end SchurFormal.SamplerTrigVM
