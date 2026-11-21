module
public import Schur.NativeCircuitCompilerCore
public import Schur.NativeExpressionCompilerBinaryLayout
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

@[expose] def sequenceShape (B : ℕ) (P Q : Program) : ProgramShape where
  realRegisters := P.realRegisters+Q.realRegisters
  extraNaturals := B+(P.extraNaturals+3-B)+(Q.extraNaturals+3-B)-3
  extraLabels := (P.extraLabels+1)+(Q.extraLabels+1)
  literals := P.literals+Q.literals

variable {B : ℕ} {f g : (Fin B→ℕ)→Fin B→ℕ}
  {s t : (Fin B→ℕ)→Prop} {cp cq : (Fin B→ℕ)→ℕ}

@[expose] def sequenceLeftNaturals (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    Fin (p.program.extraNaturals+3) ↪
      Fin ((sequenceShape B p.program q.program).extraNaturals+3) :=
  tableBank B B p.tableFits (by omega) (by dsimp [sequenceShape]; omega)

@[expose] def sequenceRightNaturals (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    Fin (q.program.extraNaturals+3) ↪
      Fin ((sequenceShape B p.program q.program).extraNaturals+3) :=
  tableBank B (B+(p.program.extraNaturals+3-B)) q.tableFits (by omega)
    (by dsimp [sequenceShape]; omega)

@[expose] def sequenceLeftLabels (P Q : Program) :
    Fin (P.extraLabels+1) ↪ Fin ((sequenceShape B P Q).extraLabels+1) :=
  labelOffset 0 (by dsimp [sequenceShape]; omega)
@[expose] def sequenceRightLabels (P Q : Program) :
    Fin (Q.extraLabels+1) ↪ Fin ((sequenceShape B P Q).extraLabels+1) :=
  labelOffset (P.extraLabels+1) (by dsimp [sequenceShape]; omega)
@[expose] def sequenceReturn (P Q : Program) :
    Fin ((sequenceShape B P Q).extraLabels+1) :=
  ⟨(P.extraLabels+1)+(Q.extraLabels+1),by dsimp [sequenceShape]; omega⟩

theorem sequence_labels_disjoint (P Q : Program)
    (i : Fin (P.extraLabels+1)) (j : Fin (Q.extraLabels+1)) :
    sequenceLeftLabels (B:=B) P Q i ≠ sequenceRightLabels P Q j := by
  intro h
  have hh := congrArg Fin.val h
  change 0+i.val = P.extraLabels+1+j.val at hh
  omega

@[expose] def sequenceLeftBlock (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    FiniteBlock (sequenceShape B p.program q.program) where
  source := p.program
  reals := binaryLeftReals p.program q.program
  naturals := sequenceLeftNaturals hB p q
  labels := sequenceLeftLabels p.program q.program
  literals := binaryLeftLiterals p.program q.program
  returnLabel := p.returnPC
  returnBase := 0
  returnCode := p.returnCode
  continuation := sequenceRightLabels p.program q.program 0

@[expose] def sequenceRightBlock (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    FiniteBlock (sequenceShape B p.program q.program) where
  source := q.program
  reals := binaryRightReals p.program q.program
  naturals := sequenceRightNaturals hB p q
  labels := sequenceRightLabels p.program q.program
  literals := binaryRightLiterals p.program q.program
  returnLabel := q.returnPC
  returnBase := 0
  returnCode := q.returnCode
  continuation := sequenceReturn (B:=B) p.program q.program

@[expose] def sequenceFallback (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq)
    (_pc : Fin ((sequenceShape B p.program q.program).extraLabels+1)) :
    ShapeCode (sequenceShape B p.program q.program) := .halt 0

@[expose] def sequenceProgram (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) : Program :=
  linkedProgram (sequenceShape B p.program q.program) (binaryConstants p.program q.program)
    (sequenceFallback hB p q) [sequenceLeftBlock hB p q,sequenceRightBlock hB p q]

theorem sequence_table_fits (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    B ≤ (sequenceProgram hB p q).extraNaturals+3 := by
  dsimp [sequenceProgram,linkedProgram,sequenceShape]
  omega

@[expose] def sequenceLeftEmbedding (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    SubroutineEmbedding p.program (sequenceProgram hB p q) :=
  finiteBlockEmbedding (s:=sequenceShape B p.program q.program)
    (binaryConstants p.program q.program) (sequenceFallback hB p q)
    [] [sequenceRightBlock hB p q] (sequenceLeftBlock hB p q)
    (binaryConstants_left p.program q.program) (by intro b hb; simp at hb)

@[expose] def sequenceRightEmbedding (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    SubroutineEmbedding q.program (sequenceProgram hB p q) :=
  finiteBlockEmbedding (s:=sequenceShape B p.program q.program)
    (binaryConstants p.program q.program) (sequenceFallback hB p q)
    [sequenceLeftBlock hB p q] [] (sequenceRightBlock hB p q)
    (binaryConstants_right p.program q.program) (by
      intro b hb i j
      simp only [List.mem_singleton] at hb
      subst b
      exact sequence_labels_disjoint p.program q.program i j)

theorem sequenceLeft_table (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) (i : Fin B) :
    (sequenceLeftEmbedding hB p q).naturals (tableRegister p.program B p.tableFits i) =
      tableRegister (sequenceProgram hB p q) B (sequence_table_fits hB p q) i := by
  exact tableBank_table B B p.tableFits (by omega) (by dsimp [sequenceShape]; omega) i

theorem sequenceRight_table (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) (i : Fin B) :
    (sequenceRightEmbedding hB p q).naturals (tableRegister q.program B q.tableFits i) =
      tableRegister (sequenceProgram hB p q) B (sequence_table_fits hB p q) i := by
  exact tableBank_table B (B+(p.program.extraNaturals+3-B)) q.tableFits
    (by omega) (by dsimp [sequenceShape]; omega) i

theorem sequenceProgram_scalar (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq)
    (pc : Fin ((sequenceProgram hB p q).extraLabels+1)) :
    ScalarOnly ((sequenceProgram hB p q).code pc) := by
  apply linkedCode_scalar (shape:=sequenceShape B p.program q.program)
  · intro i
    trivial
  · intro b hb
    simp at hb
    rcases hb with rfl | rfl
    · exact p.scalar
    · exact q.scalar

theorem sequenceBlocks_before_return (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq)
    (b : FiniteBlock (sequenceShape B p.program q.program))
    (hb : b ∈ [sequenceLeftBlock hB p q,sequenceRightBlock hB p q])
    (i : Fin (b.source.extraLabels+1)) :
    (b.labels i).val < (sequenceReturn (B:=B) p.program q.program).val := by
  simp at hb
  rcases hb with rfl | rfl
  · have hi : i.val < p.program.extraLabels+1 := i.isLt
    change 0+i.val < (p.program.extraLabels+1)+(q.program.extraLabels+1)
    omega
  · have hi : i.val < q.program.extraLabels+1 := i.isLt
    change (p.program.extraLabels+1)+i.val < (p.program.extraLabels+1)+(q.program.extraLabels+1)
    omega

theorem sequenceProgram_code_return (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    (sequenceProgram hB p q).code (sequenceReturn (B:=B) p.program q.program) = .halt 0 := by
  have hout : ∀ b ∈ [sequenceLeftBlock hB p q,sequenceRightBlock hB p q],∀ i,
      b.labels i ≠ sequenceReturn (B:=B) p.program q.program := by
    intro b hb i heq
    have hh := congrArg Fin.val heq
    have hlt := sequenceBlocks_before_return hB p q b hb i
    change _ = (p.program.extraLabels+1)+(q.program.extraLabels+1) at hh
    change _ < (p.program.extraLabels+1)+(q.program.extraLabels+1) at hlt
    omega
  exact linkedCode_fallback (shape:=sequenceShape B p.program q.program)
    (sequenceFallback hB p q) [sequenceLeftBlock hB p q,sequenceRightBlock hB p q]
    (sequenceReturn (B:=B) p.program q.program) hout

theorem sequenceLeft_entry_zero (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    (sequenceLeftEmbedding hB p q).labels 0 = 0 := by
  apply Fin.ext
  rfl

end SchurFormal.NativeControl.Compiler
