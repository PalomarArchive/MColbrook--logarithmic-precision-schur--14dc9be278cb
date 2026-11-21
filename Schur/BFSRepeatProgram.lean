module
public import Schur.BFSLevelControls
public import Schur.BFSLevelLinking
public import Schur.FiniteBlockExecution
public section
namespace SchurFormal.BFSRepeatVM
open SchurFormal.Operational SchurFormal.BFSLevelVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

@[expose] def repeatShape (k : LocalSplitKernel) : ProgramShape where
  realRegisters := 224
  extraNaturals := 253
  extraLabels := 20+(levelProgram k).extraLabels
  literals := (levelProgram k).literals

instance repeatShape_realRegisters_neZero (k : LocalSplitKernel) : NeZero (repeatShape k).realRegisters :=
  ⟨by change (224 : ℕ)≠0; decide⟩

@[expose] def repeatConstants (k : LocalSplitKernel) (i : Fin (repeatShape k).literals) : ℚ :=
  (levelProgram k).constants i

@[expose] def repeatFallback (k : LocalSplitKernel) (pc : Fin ((repeatShape k).extraLabels+1)) : ShapeCode (repeatShape k) :=
  match pc.val with
  | 0=>.natural 23 0 1
  | 1=>.natural 29 2 2
  | 2=>.natural 30 0 3
  | 3=>.natural 31 1 4
  | 4=>.naturalEqual 8 0 19 5
  | 5=>.naturalLess 58 59 6 18
  | 6=>.naturalArithmetic .mod 22 58 29 7
  | 7=>.jump 20
  | 10=>.naturalEqual 23 30 11 19
  | 11=>.naturalArithmetic .add 58 58 31 4
  | 18=>.natural 23 1 19
  | _=>.halt 30

@[expose] def repeatBlock (k : LocalSplitKernel) : FiniteBlock (repeatShape k) where
  source := levelProgram k
  reals := labelOffset 0 (by change (0+224 : ℕ) ≤ 224; decide)
  naturals := labelOffset 0 (by change (0+256 : ℕ) ≤ 256; decide)
  labels := labelOffset 20 (by change 20+((levelProgram k).extraLabels+1) ≤ 20+(levelProgram k).extraLabels+1; omega)
  literals := labelOffset 0 (by change 0+(levelProgram k).literals ≤ (levelProgram k).literals; omega)
  returnLabel := controlLabel k 1199 (by decide)
  returnBase := 30
  returnCode := level_code_1199 k
  continuation := 10

@[expose] def repeatProgram (k : LocalSplitKernel) : Program :=
  linkedProgram (repeatShape k) (repeatConstants k) (repeatFallback k) [repeatBlock k]

instance repeatProgram_realRegisters_neZero (k : LocalSplitKernel) : NeZero (repeatProgram k).realRegisters :=
  ⟨by change (224 : ℕ)≠0; decide⟩

theorem repeat_block_constants (k : LocalSplitKernel) :
    ∀i,repeatConstants k ((repeatBlock k).literals i)=(levelProgram k).constants i := by
  intro i
  apply congrArg (levelProgram k).constants
  apply Fin.ext
  change 0+i.val=i.val
  omega

@[expose] def repeatEmbedding (k : LocalSplitKernel) : SubroutineEmbedding (levelProgram k) (repeatProgram k) :=
  finiteBlockEmbedding (repeatConstants k) (repeatFallback k) [] [] (repeatBlock k)
    (repeat_block_constants k) (by simp)

theorem repeat_program_control (k : LocalSplitKernel) (pc : Fin ((repeatShape k).extraLabels+1))
    (hpc : pc.val<20) : (repeatProgram k).code pc=repeatFallback k pc := by
  apply SchurFormal.NativeControl.Compiler.linkedCode_fallback
  intro b hb i heq
  simp only [List.mem_singleton] at hb
  subst b
  have hv := congrArg Fin.val heq
  change 20+i.val=pc.val at hv
  omega

theorem repeat_level_return_code (k : LocalSplitKernel) :
    (repeatProgram k).code ((repeatBlock k).labels (repeatBlock k).returnLabel)=.jump (repeatBlock k).continuation := by
  exact linkedCode_return (repeatFallback k) [] [] (repeatBlock k) (by simp)

end SchurFormal.BFSRepeatVM
