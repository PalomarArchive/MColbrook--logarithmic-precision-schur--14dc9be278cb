module
public import Schur.NativeExpressionCompilerLink

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

@[expose] def binaryShape (P Q : Program) : ProgramShape where
  realRegisters := P.realRegisters + Q.realRegisters
  extraNaturals := P.extraNaturals + Q.extraNaturals + 1
  extraLabels := (P.extraLabels + 1) + (Q.extraLabels + 1) + 1
  literals := P.literals + Q.literals

@[expose] def binaryLeftReals (P Q : Program) :
    Fin P.realRegisters ↪ Fin (binaryShape P Q).realRegisters :=
  labelOffset 0 (by dsimp [binaryShape]; omega)

@[expose] def binaryRightReals (P Q : Program) :
    Fin Q.realRegisters ↪ Fin (binaryShape P Q).realRegisters :=
  labelOffset P.realRegisters (by dsimp [binaryShape]; omega)

@[expose] def binaryLeftNaturals (P Q : Program) :
    Fin (P.extraNaturals + 3) ↪ Fin ((binaryShape P Q).extraNaturals + 3) :=
  naturalBank 4 (by decide) (by dsimp [binaryShape]; omega)

@[expose] def binaryRightNaturals (P Q : Program) :
    Fin (Q.extraNaturals + 3) ↪ Fin ((binaryShape P Q).extraNaturals + 3) :=
  naturalBank (4 + P.extraNaturals) (by omega) (by dsimp [binaryShape]; omega)

@[expose] def binaryLeftLabels (P Q : Program) :
    Fin (P.extraLabels + 1) ↪ Fin ((binaryShape P Q).extraLabels + 1) :=
  labelOffset 0 (by dsimp [binaryShape]; omega)

@[expose] def binaryRightLabels (P Q : Program) :
    Fin (Q.extraLabels + 1) ↪ Fin ((binaryShape P Q).extraLabels + 1) :=
  labelOffset (P.extraLabels + 1) (by dsimp [binaryShape]; omega)

@[expose] def binaryLeftLiterals (P Q : Program) :
    Fin P.literals ↪ Fin (binaryShape P Q).literals :=
  labelOffset 0 (by dsimp [binaryShape]; omega)

@[expose] def binaryRightLiterals (P Q : Program) :
    Fin Q.literals ↪ Fin (binaryShape P Q).literals :=
  labelOffset P.literals (by dsimp [binaryShape]; omega)

@[expose] def binaryConstants (P Q : Program) (i : Fin (binaryShape P Q).literals) : ℚ :=
  if hi : i.val < P.literals then P.constants ⟨i.val, hi⟩
  else Q.constants ⟨i.val - P.literals, by have h := i.isLt; dsimp [binaryShape] at h; omega⟩

theorem binaryConstants_left (P Q : Program) (i : Fin P.literals) :
    binaryConstants P Q (binaryLeftLiterals P Q i) = P.constants i := by
  simp [binaryConstants, binaryLeftLiterals, labelOffset, i.isLt]

theorem binaryConstants_right (P Q : Program) (i : Fin Q.literals) :
    binaryConstants P Q (binaryRightLiterals P Q i) = Q.constants i := by
  unfold binaryConstants
  split_ifs with h
  · change P.literals + i.val < P.literals at h
    omega
  · congr 1
    apply Fin.ext
    change P.literals + i.val - P.literals = i.val
    omega

@[expose] def binaryOutput (P Q : Program) : Fin ((binaryShape P Q).extraNaturals + 3) :=
  ⟨3, by dsimp [binaryShape]; omega⟩

@[expose] def binaryTail (P Q : Program) : Fin ((binaryShape P Q).extraLabels + 1) :=
  ⟨(P.extraLabels + 1) + (Q.extraLabels + 1), by dsimp [binaryShape]; omega⟩

@[expose] def binaryReturn (P Q : Program) : Fin ((binaryShape P Q).extraLabels + 1) :=
  ⟨(P.extraLabels + 1) + (Q.extraLabels + 1) + 1, by dsimp [binaryShape]; omega⟩

theorem binary_labels_disjoint (P Q : Program)
    (i : Fin (P.extraLabels + 1)) (j : Fin (Q.extraLabels + 1)) :
    binaryLeftLabels P Q i ≠ binaryRightLabels P Q j := by
  intro h
  have hv := congrArg Fin.val h
  change 0 + i.val = (P.extraLabels + 1) + j.val at hv
  omega

theorem binaryLeft_before_tail (P Q : Program) (i : Fin (P.extraLabels + 1)) :
    (binaryLeftLabels P Q i).val < (binaryTail P Q).val := by
  change 0 + i.val < (P.extraLabels + 1) + (Q.extraLabels + 1)
  omega

theorem binaryRight_before_tail (P Q : Program) (i : Fin (Q.extraLabels + 1)) :
    (binaryRightLabels P Q i).val < (binaryTail P Q).val := by
  change (P.extraLabels + 1) + i.val < (P.extraLabels + 1) + (Q.extraLabels + 1)
  omega

variable {v₁ v₂ : (Fin 3 → ℕ) → ℕ}
  {s₁ s₂ : (Fin 3 → ℕ) → Prop} {c₁ c₂ : (Fin 3 → ℕ) → ℕ}

@[expose] def binaryLeftBlock (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂) :
    FiniteBlock (binaryShape p.program q.program) where
  source := p.program
  reals := binaryLeftReals p.program q.program
  naturals := binaryLeftNaturals p.program q.program
  labels := binaryLeftLabels p.program q.program
  literals := binaryLeftLiterals p.program q.program
  returnLabel := p.returnPC
  returnBase := p.output
  returnCode := p.returnCode
  continuation := binaryRightLabels p.program q.program 0

@[expose] def binaryRightBlock (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂) :
    FiniteBlock (binaryShape p.program q.program) where
  source := q.program
  reals := binaryRightReals p.program q.program
  naturals := binaryRightNaturals p.program q.program
  labels := binaryRightLabels p.program q.program
  literals := binaryRightLiterals p.program q.program
  returnLabel := q.returnPC
  returnBase := q.output
  returnCode := q.returnCode
  continuation := binaryTail p.program q.program

@[expose] def binaryFallback (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) (pc : Fin ((binaryShape p.program q.program).extraLabels + 1)) :
    ShapeCode (binaryShape p.program q.program) :=
  if pc = binaryTail p.program q.program then
    .naturalArithmetic op (binaryOutput p.program q.program)
      (binaryLeftNaturals p.program q.program p.output)
      (binaryRightNaturals p.program q.program q.output) (binaryReturn p.program q.program)
  else .halt (binaryOutput p.program q.program)

@[expose] def binaryProgram (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) : Program :=
  linkedProgram (binaryShape p.program q.program) (binaryConstants p.program q.program)
    (binaryFallback p q op) [binaryLeftBlock p q, binaryRightBlock p q]

@[expose] def binaryLeftEmbedding (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) : SubroutineEmbedding p.program (binaryProgram p q op) :=
  finiteBlockEmbedding (s := binaryShape p.program q.program)
    (binaryConstants p.program q.program) (binaryFallback p q op) [] [binaryRightBlock p q]
    (binaryLeftBlock p q) (binaryConstants_left p.program q.program)
    (by intro b hb; simp at hb)

@[expose] def binaryRightEmbedding (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) : SubroutineEmbedding q.program (binaryProgram p q op) :=
  finiteBlockEmbedding (s := binaryShape p.program q.program)
    (binaryConstants p.program q.program) (binaryFallback p q op) [binaryLeftBlock p q] []
    (binaryRightBlock p q) (binaryConstants_right p.program q.program) (by
      intro b hb i j
      simp only [List.mem_singleton] at hb
      subst b
      exact binary_labels_disjoint p.program q.program i j)

theorem binaryLeftEmbedding_inputs (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) (i : Fin 3) :
    (binaryLeftEmbedding p q op).naturals (inputRegister p.program i) =
      inputRegister (binaryProgram p q op) i := by
  exact naturalBank_input (a := p.program.extraNaturals)
    (b := (binaryShape p.program q.program).extraNaturals)
    4 (by decide) (by dsimp [binaryShape]; omega) i

theorem binaryRightEmbedding_inputs (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) (i : Fin 3) :
    (binaryRightEmbedding p q op).naturals (inputRegister q.program i) =
      inputRegister (binaryProgram p q op) i := by
  exact naturalBank_input (a := q.program.extraNaturals)
    (b := (binaryShape p.program q.program).extraNaturals)
    (4 + p.program.extraNaturals) (by omega)
    (by dsimp [binaryShape]; omega) i

theorem binaryProgram_scalar (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) (pc : Fin ((binaryProgram p q op).extraLabels + 1)) :
    ScalarOnly ((binaryProgram p q op).code pc) := by
  apply linkedCode_scalar (shape := binaryShape p.program q.program)
  · intro k
    unfold binaryFallback
    split <;> trivial
  · intro b hb
    simp at hb
    rcases hb with rfl | rfl
    · exact p.scalar
    · exact q.scalar

theorem binaryBlocks_before_tail (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (b : FiniteBlock (binaryShape p.program q.program))
    (hb : b ∈ [binaryLeftBlock p q, binaryRightBlock p q])
    (i : Fin (b.source.extraLabels + 1)) :
    (b.labels i).val < (binaryTail p.program q.program).val := by
  simp at hb
  rcases hb with rfl | rfl
  · exact binaryLeft_before_tail p.program q.program i
  · exact binaryRight_before_tail p.program q.program i

theorem binaryProgram_code_tail (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) :
    (binaryProgram p q op).code (binaryTail p.program q.program) =
      .naturalArithmetic op (binaryOutput p.program q.program)
        (binaryLeftNaturals p.program q.program p.output)
        (binaryRightNaturals p.program q.program q.output) (binaryReturn p.program q.program) := by
  have hout : ∀ b ∈ [binaryLeftBlock p q, binaryRightBlock p q], ∀ i,
      b.labels i ≠ binaryTail p.program q.program := by
    intro b hb i heq
    have hv := congrArg Fin.val heq
    have hlt := binaryBlocks_before_tail p q b hb i
    omega
  have hf := linkedCode_fallback (shape := binaryShape p.program q.program)
    (binaryFallback p q op) [binaryLeftBlock p q, binaryRightBlock p q]
    (binaryTail p.program q.program) hout
  exact hf.trans (by simp [binaryFallback])

theorem binaryProgram_code_return (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) :
    (binaryProgram p q op).code (binaryReturn p.program q.program) =
      .halt (binaryOutput p.program q.program) := by
  have hout : ∀ b ∈ [binaryLeftBlock p q, binaryRightBlock p q], ∀ i,
      b.labels i ≠ binaryReturn p.program q.program := by
    intro b hb i heq
    have hv := congrArg Fin.val heq
    have hlt := binaryBlocks_before_tail p q b hb i
    change _ = (p.program.extraLabels + 1) + (q.program.extraLabels + 1) + 1 at hv
    change _ < (p.program.extraLabels + 1) + (q.program.extraLabels + 1) at hlt
    omega
  have hne : binaryReturn p.program q.program ≠ binaryTail p.program q.program := by
    intro heq
    have hv := congrArg Fin.val heq
    change (p.program.extraLabels + 1) + (q.program.extraLabels + 1) + 1 =
      (p.program.extraLabels + 1) + (q.program.extraLabels + 1) at hv
    omega
  have hf := linkedCode_fallback (shape := binaryShape p.program q.program)
    (binaryFallback p q op) [binaryLeftBlock p q, binaryRightBlock p q]
    (binaryReturn p.program q.program) hout
  exact hf.trans (by simp only [binaryFallback, ite_eq_right hne])

theorem binaryLeft_output_val (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂) :
    (binaryLeftNaturals p.program q.program p.output).val = 4 := by
  have h := naturalBank_extra_val (a := p.program.extraNaturals)
    (b := (binaryShape p.program q.program).extraNaturals)
    4 (by decide) (by dsimp [binaryShape]; omega) p.output (by rw [p.outputIndex])
  simpa only [binaryLeftNaturals, p.outputIndex, Nat.sub_self, Nat.add_zero] using h

theorem binaryRight_output_val (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂) :
    (binaryRightNaturals p.program q.program q.output).val = 4 + p.program.extraNaturals := by
  have h := naturalBank_extra_val (a := q.program.extraNaturals)
    (b := (binaryShape p.program q.program).extraNaturals)
    (4 + p.program.extraNaturals) (by omega) (by dsimp [binaryShape]; omega)
    q.output (by rw [q.outputIndex])
  simpa only [binaryRightNaturals, q.outputIndex, Nat.sub_self, Nat.add_zero] using h

theorem binaryRight_avoids_left_output (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) :
    ∀ i, (binaryRightEmbedding p q op).naturals i ≠
      binaryLeftNaturals p.program q.program p.output := by
  apply naturalBank_avoids (a := q.program.extraNaturals)
    (b := (binaryShape p.program q.program).extraNaturals)
    (4 + p.program.extraNaturals) (by omega) (by dsimp [binaryShape]; omega)
  · rw [binaryLeft_output_val p q]
    decide
  · left
    rw [binaryLeft_output_val p q]
    have h := p.extra_pos
    omega

theorem binaryLeft_entry_zero (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) :
    (binaryLeftEmbedding p q op).labels 0 = 0 := by
  apply Fin.ext
  change 0 + (0 : Fin (p.program.extraLabels + 1)).val = 0
  simp

#print axioms binaryConstants_left
#print axioms binaryConstants_right
#print axioms binary_labels_disjoint
#print axioms binaryLeft_before_tail
#print axioms binaryRight_before_tail
#print axioms binaryLeftEmbedding_inputs
#print axioms binaryRightEmbedding_inputs
#print axioms binaryProgram_scalar
#print axioms binaryBlocks_before_tail
#print axioms binaryProgram_code_tail
#print axioms binaryProgram_code_return
#print axioms binaryLeft_output_val
#print axioms binaryRight_output_val
#print axioms binaryRight_avoids_left_output
#print axioms binaryLeft_entry_zero
end SchurFormal.NativeControl.Compiler
