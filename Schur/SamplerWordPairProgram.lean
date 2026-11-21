module

public import Schur.RandomWordLinked

/-! Two uniform packets are sampled before any radial guard. The finite
program retains both actual native words and both dyadic endpoints. -/

public section
namespace SchurFormal.SamplerWordPairVM
open SchurFormal.Operational SchurFormal.RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

@[expose] def pairShape : ProgramShape := ⟨4, 10, 39, 0⟩
instance pairShape_realRegisters : NeZero pairShape.realRegisters := ⟨by decide⟩

@[expose] def pairBlock (start : ℕ) (h : start + 16 ≤ 40) (next : Fin 40) :
    FiniteBlock pairShape where
  source := wordProgram
  reals := labelOffset 0 (by decide)
  naturals := labelOffset 0 (by decide)
  labels := labelOffset start h
  literals := labelOffset 0 (by decide)
  returnLabel := 15
  returnBase := 5
  returnCode := rfl
  continuation := next

@[expose] def pairFirst : FiniteBlock pairShape := pairBlock 2 (by decide) 18
@[expose] def pairSecond : FiniteBlock pairShape := pairBlock 21 (by decide) 37
@[expose] def pairConstants : Fin 0 → ℚ := Fin.elim0

@[expose] def pairFallback (pc : Fin 40) : ShapeCode pairShape :=
  match pc.val with
  | 0 => .natural 10 0 1
  | 1 => .jump 2
  | 18 => .copy 2 0 19
  | 19 => .naturalArithmetic .add 11 5 10 20
  | 20 => .jump 21
  | 37 => .copy 3 0 38
  | 38 => .naturalArithmetic .add 12 5 10 39
  | _ => .halt 0

@[expose] def pairProgram : Program :=
  linkedProgram pairShape pairConstants pairFallback [pairFirst, pairSecond]
instance pairProgram_realRegisters : NeZero pairProgram.realRegisters := ⟨by decide⟩

theorem pair_blocks_disjoint :
    ∀ c ∈ ([pairFirst] : List (FiniteBlock pairShape)), ∀ i j,
      c.labels i ≠ pairSecond.labels j := by
  intro c hc i j
  have he : c = pairFirst := List.mem_singleton.mp hc
  subst c
  exact labelOffset_ne 2 21 (by decide) (by decide) (by decide) i j

@[expose] def pairFirstEmbedding : SubroutineEmbedding wordProgram pairProgram :=
  finiteBlockEmbedding (s := pairShape) pairConstants pairFallback [] [pairSecond] pairFirst
    (by intro i; exact Fin.elim0 i) (by simp)

@[expose] def pairSecondEmbedding : SubroutineEmbedding wordProgram pairProgram :=
  finiteBlockEmbedding (s := pairShape) pairConstants pairFallback [pairFirst] [] pairSecond
    (by intro i; exact Fin.elim0 i) pair_blocks_disjoint

theorem pair_code_outside (pc : Fin 40)
    (hpc : pc.val < 2 ∨ (18 ≤ pc.val ∧ pc.val < 21) ∨ 37 ≤ pc.val) :
    pairProgram.code pc = pairFallback pc := by
  have h1 : ∀ i, pairFirst.labels i ≠ pc := by
    intro i he
    have hv := congrArg Fin.val he
    change 2 + i.val = pc.val at hv
    have hi : i.val < 16 := i.isLt
    omega
  have h2 : ∀ i, pairSecond.labels i ≠ pc := by
    intro i he
    have hv := congrArg Fin.val he
    change 21 + i.val = pc.val at hv
    have hi : i.val < 16 := i.isLt
    omega
  simp only [pairProgram, linkedProgram, linkedCode, blockCodeAt_none _ _ h1,
    blockCodeAt_none _ _ h2, Option.getD_none]

theorem pair_code_return_first : pairProgram.code 17 = .jump 18 :=
  linkedCode_return pairFallback [] [pairSecond] pairFirst (by simp)

theorem pair_code_return_second : pairProgram.code 36 = .jump 37 :=
  linkedCode_return pairFallback [pairFirst] [] pairSecond pair_blocks_disjoint

theorem pair_state_ext {s t : MachineState pairProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

@[expose] def pairInitialize (s : MachineState pairProgram) : MachineState pairProgram :=
  { s with pc := 2, naturals := Function.update s.naturals 10 0 }

theorem pair_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState pairProgram) (hpc : s.pc = 0) (hs : s.status = .running) :
    runFrom pairProgram A tape s 2 = pairInitialize s := by
  have h0 := pair_code_outside 0 (Or.inl (by decide))
  have h1 := pair_code_outside 1 (Or.inl (by decide))
  simp only [pairFallback] at h0 h1
  apply pair_state_ext
  all_goals simp [runFrom, transition, hpc, hs, h0, h1, pairInitialize]

@[expose] def pairMiddle (s : MachineState pairProgram) : MachineState pairProgram :=
  { s with
    pc := 21
    reals := Function.update s.reals 2 (s.reals 0)
    naturals := Function.update s.naturals 11 (s.naturals 5) }

theorem pair_middle_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState pairProgram) (hpc : s.pc = 17) (hs : s.status = .running)
    (hz : s.naturals 10 = 0) :
    runFrom pairProgram A tape s 4 = pairMiddle s := by
  have h18 := pair_code_outside 18 (Or.inr (Or.inl (by decide)))
  have h19 := pair_code_outside 19 (Or.inr (Or.inl (by decide)))
  have h20 := pair_code_outside 20 (Or.inr (Or.inl (by decide)))
  simp only [pairFallback] at h18 h19 h20
  apply pair_state_ext
  all_goals simp [runFrom, transition, hpc, hs, hz, pair_code_return_first,
    h18, h19, h20, pairMiddle, naturalOperation]

@[expose] def pairFinish (s : MachineState pairProgram) : MachineState pairProgram :=
  { s with
    pc := 39
    reals := Function.update s.reals 3 (s.reals 0)
    naturals := Function.update s.naturals 12 (s.naturals 5) }

theorem pair_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState pairProgram) (hpc : s.pc = 36) (hs : s.status = .running)
    (hz : s.naturals 10 = 0) :
    runFrom pairProgram A tape s 3 = pairFinish s := by
  have h37 := pair_code_outside 37 (Or.inr (Or.inr (by decide)))
  have h38 := pair_code_outside 38 (Or.inr (Or.inr (by decide)))
  simp only [pairFallback] at h37 h38
  apply pair_state_ext
  all_goals simp [runFrom, transition, hpc, hs, hz, pair_code_return_second,
    h37, h38, pairFinish, naturalOperation]

end SchurFormal.SamplerWordPairVM
