module

public import Schur.SamplerBinadeSelector
public import Schur.SubroutineFrame
public import Schur.StoredSign

/-! Native-word binade reduction with a relocated integer selector. The
caller's input-size and request registers remain distinct from its
temporary selector numerator. No Float-to-natural instruction is used. -/

public section
namespace SchurFormal.SamplerBinadeVM
open SchurFormal.Operational SchurFormal.SelectorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

@[expose] def binadeShape : ProgramShape := ⟨4, 12, 21, 1⟩
instance binadeShape_reals : NeZero binadeShape.realRegisters := ⟨by decide⟩
instance binadeShape_literals : NeZero binadeShape.literals := ⟨by decide⟩

@[expose] def binadeNaturals : Fin 9 ↪ Fin 15 where
  toFun i := ⟨if i.val = 0 then 14 else i.val, by split <;> omega⟩
  inj' := by
    intro i j he
    have hv := congrArg Fin.val he
    dsimp at hv
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    all_goals simp only [hi, hj, ite_true, ite_false] at hv
    all_goals apply Fin.ext; omega

@[expose] def binadeBlock : FiniteBlock binadeShape where
  source := selectorProgram
  reals := labelOffset 0 (by decide)
  naturals := binadeNaturals
  labels := labelOffset 4 (by decide)
  literals := labelOffset 0 (by decide)
  returnLabel := 9
  returnBase := 5
  returnCode := rfl
  continuation := 14

@[expose] def binadeConstants : Fin 1 → ℚ := fun _ => 0

@[expose] def binadeFallback (pc : Fin 22) : ShapeCode binadeShape :=
  match pc.val with
  | 0 => .natural 8 1 1
  | 1 => .naturalArithmetic .add 14 11 8 2
  | 2 => .natural 3 2 3
  | 3 => .natural 4 2 4
  | 14 => .castNatural 0 11 15
  | 15 => .castNatural 1 6 16
  | 16 => .arithmetic .div 0 0 1 17
  | 17 => .naturalArithmetic .sub 7 12 5 18
  | 18 => .castNatural 2 7 19
  | 19 => .literal 3 0 20
  | 20 => .arithmetic .sub 2 3 2 21
  | _ => .halt 0

@[expose] def binadeProgram : Program :=
  linkedProgram binadeShape binadeConstants binadeFallback [binadeBlock]
instance binadeProgram_reals : NeZero binadeProgram.realRegisters := ⟨by decide⟩
instance binadeProgram_literals : NeZero binadeProgram.literals := ⟨by decide⟩

@[expose] def binadeEmbedding : SubroutineEmbedding selectorProgram binadeProgram :=
  finiteBlockEmbedding (s := binadeShape) binadeConstants binadeFallback [] [] binadeBlock
    (by intro i; exact Fin.elim0 i) (by simp)

theorem binade_code_outside (pc : Fin 22) (hpc : pc.val < 4 ∨ 14 ≤ pc.val) :
    binadeProgram.code pc = binadeFallback pc := by
  have hn : ∀ i, binadeBlock.labels i ≠ pc := by
    intro i he
    have hv := congrArg Fin.val he
    change 4 + i.val = pc.val at hv
    have hi : i.val < 10 := i.isLt
    omega
  simp only [binadeProgram, linkedProgram, linkedCode, blockCodeAt_none _ _ hn,
    Option.getD_none]

theorem binade_code_return : binadeProgram.code 13 = .jump 14 :=
  linkedCode_return binadeFallback [] [] binadeBlock (by simp)

theorem binade_state_ext {s t : MachineState binadeProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

@[expose] def binadeInitialize (s : MachineState binadeProgram) : MachineState binadeProgram :=
  { s with
    pc := 4
    naturals := Function.update (Function.update (Function.update
      (Function.update s.naturals 8 1) 14 (s.naturals 11 + 1)) 3 2) 4 2 }

theorem binade_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState binadeProgram) (hpc : s.pc = 0) (hs : s.status = .running) :
    runFrom binadeProgram A tape s 4 = binadeInitialize s := by
  have h0 := binade_code_outside 0 (Or.inl (by decide))
  have h1 := binade_code_outside 1 (Or.inl (by decide))
  have h2 := binade_code_outside 2 (Or.inl (by decide))
  have h3 := binade_code_outside 3 (Or.inl (by decide))
  simp only [binadeFallback] at h0 h1 h2 h3
  apply binade_state_ext
  all_goals simp [runFrom, transition, hpc, hs, h0, h1, h2, h3,
    binadeInitialize, naturalOperation]


@[expose] noncomputable def binadeFinish (s : MachineState binadeProgram) (b : ℕ) :
    MachineState binadeProgram :=
  let word := roundBits b ((s.naturals 11 : ℕ) : ℝ)
  let power := roundBits b ((s.naturals 6 : ℕ) : ℝ)
  let reduced := roundBits b (realValue word / realValue power)
  let difference := s.naturals 12 - s.naturals 5
  let absoluteExponent := roundBits b (difference : ℝ)
  let zero := roundBits b 0
  let exponent := roundBits b (realValue zero - realValue absoluteExponent)
  { s with
    pc := 21
    reals := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.reals 0 word) 1 power) 0 reduced)
        2 absoluteExponent) 3 zero) 2 exponent
    naturals := Function.update s.naturals 7 difference }

theorem binade_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState binadeProgram) (b : ℕ) (hpc : s.pc = 13)
    (hs : s.status = .running) (hp : s.precision = some b)
    (hden : realValue (roundBits b ((s.naturals 6 : ℕ) : ℝ)) ≠ 0) :
    runFrom binadeProgram A tape s 8 = binadeFinish s b := by
  have h14 := binade_code_outside 14 (Or.inr (by decide))
  have h15 := binade_code_outside 15 (Or.inr (by decide))
  have h16 := binade_code_outside 16 (Or.inr (by decide))
  have h17 := binade_code_outside 17 (Or.inr (by decide))
  have h18 := binade_code_outside 18 (Or.inr (by decide))
  have h19 := binade_code_outside 19 (Or.inr (by decide))
  have h20 := binade_code_outside 20 (Or.inr (by decide))
  have hc0 : (binadeProgram.constants 0 : ℝ) = 0 := by
    change ((0 : ℚ) : ℝ) = 0
    norm_num
  simp only [binadeFallback] at h14 h15 h16 h17 h18 h19 h20
  apply binade_state_ext
  all_goals simp [runFrom, transition, hpc, hs, hp, binade_code_return,
    h14, h15, h16, h17, h18, h19, h20, hc0, hden,
    binadeFinish, naturalOperation, realOperation]


end SchurFormal.SamplerBinadeVM
