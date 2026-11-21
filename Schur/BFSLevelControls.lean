module
public import Schur.BFSLevelLinking
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 65536

@[simp] theorem level_extraNaturals (k : LocalSplitKernel) : (levelProgram k).extraNaturals=253 := rfl
@[simp] theorem level_extraLabels (k : LocalSplitKernel) : (levelProgram k).extraLabels=1200+k.program.extraLabels := rfl
@[simp] theorem level_realRegisters (k : LocalSplitKernel) : (levelProgram k).realRegisters=224 := rfl

@[expose] def controlLabel (k : LocalSplitKernel) (i : ℕ) (hi : i≤1200) : Fin ((levelProgram k).extraLabels+1) :=
  ⟨i,by change i<1200+k.program.extraLabels+1; omega⟩

@[simp] theorem controlLabel_val (k : LocalSplitKernel) (i : ℕ) (hi : i≤1200) : (controlLabel k i hi).val=i := rfl

theorem controlLabel_ofNat (k : LocalSplitKernel) (i : ℕ) (hi : i≤1200) :
    (OfNat.ofNat i : Fin ((levelProgram k).extraLabels+1))=controlLabel k i hi := by
  apply Fin.ext
  change i % (1200+k.program.extraLabels+1)=i
  apply Nat.mod_eq_of_lt
  omega

@[simp] theorem level_code_0 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 0 (by decide))=.natural 30 0 (controlLabel k 1 (by decide)) := by
  have h := level_program_control k (controlLabel k 0 (by decide)) (by change 0<200 ∨ (1100≤0 ∧ 0<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 30 0 l) (controlLabel_ofNat k 1 (by decide)))

@[simp] theorem level_code_1 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1 (by decide))=.natural 31 1 (controlLabel k 2 (by decide)) := by
  have h := level_program_control k (controlLabel k 1 (by decide)) (by change 1<200 ∨ (1100≤1 ∧ 1<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 31 1 l) (controlLabel_ofNat k 2 (by decide)))

@[simp] theorem level_code_2 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 2 (by decide))=.natural 29 2 (controlLabel k 3 (by decide)) := by
  have h := level_program_control k (controlLabel k 2 (by decide)) (by change 2<200 ∨ (1100≤2 ∧ 2<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 29 2 l) (controlLabel_ofNat k 3 (by decide)))

@[simp] theorem level_code_3 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 3 (by decide))=.natural 23 0 (controlLabel k 4 (by decide)) := by
  have h := level_program_control k (controlLabel k 3 (by decide)) (by change 3<200 ∨ (1100≤3 ∧ 3<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 23 0 l) (controlLabel_ofNat k 4 (by decide)))

@[simp] theorem level_code_4 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 4 (by decide))=.naturalArithmetic .add 64 0 30 (controlLabel k 5 (by decide)) := by
  have h := level_program_control k (controlLabel k 4 (by decide)) (by change 4<200 ∨ (1100≤4 ∧ 4<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 64 0 30 l) (controlLabel_ofNat k 5 (by decide)))

@[simp] theorem level_code_5 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 5 (by decide))=.naturalArithmetic .add 68 10 30 (controlLabel k 6 (by decide)) := by
  have h := level_program_control k (controlLabel k 5 (by decide)) (by change 5<200 ∨ (1100≤5 ∧ 5<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 68 10 30 l) (controlLabel_ofNat k 6 (by decide)))

@[simp] theorem level_code_6 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 6 (by decide))=.naturalArithmetic .add 69 11 30 (controlLabel k 7 (by decide)) := by
  have h := level_program_control k (controlLabel k 6 (by decide)) (by change 6<200 ∨ (1100≤6 ∧ 6<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 69 11 30 l) (controlLabel_ofNat k 7 (by decide)))

@[simp] theorem level_code_7 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 7 (by decide))=.naturalArithmetic .add 70 12 30 (controlLabel k 8 (by decide)) := by
  have h := level_program_control k (controlLabel k 7 (by decide)) (by change 7<200 ∨ (1100≤7 ∧ 7<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 70 12 30 l) (controlLabel_ofNat k 8 (by decide)))

@[simp] theorem level_code_8 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 8 (by decide))=.naturalArithmetic .add 32 26 30 (controlLabel k 9 (by decide)) := by
  have h := level_program_control k (controlLabel k 8 (by decide)) (by change 8<200 ∨ (1100≤8 ∧ 8<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 26 30 l) (controlLabel_ofNat k 9 (by decide)))

@[simp] theorem level_code_9 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 9 (by decide))=.store 32 8 (controlLabel k 10 (by decide)) := by
  have h := level_program_control k (controlLabel k 9 (by decide)) (by change 9<200 ∨ (1100≤9 ∧ 9<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 8 l) (controlLabel_ofNat k 10 (by decide)))

@[simp] theorem level_code_10 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 10 (by decide))=.load 16 32 (controlLabel k 200 (by decide)) := by
  have h := level_program_control k (controlLabel k 10 (by decide)) (by change 10<200 ∨ (1100≤10 ∧ 10<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 16 32 l) (controlLabel_ofNat k 200 (by decide)))

@[simp] theorem level_code_11 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 11 (by decide))=.natural 3 0 (controlLabel k 12 (by decide)) := by
  have h := level_program_control k (controlLabel k 11 (by decide)) (by change 11<200 ∨ (1100≤11 ∧ 11<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 3 0 l) (controlLabel_ofNat k 12 (by decide)))

@[simp] theorem level_code_12 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 12 (by decide))=.naturalLess 3 0 (controlLabel k 13 (by decide)) (controlLabel k 1100 (by decide)) := by
  have h := level_program_control k (controlLabel k 12 (by decide)) (by change 12<200 ∨ (1100≤12 ∧ 12<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalLess 3 0 l r) (controlLabel_ofNat k 13 (by decide)) (controlLabel_ofNat k 1100 (by decide)))

@[simp] theorem level_code_13 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 13 (by decide))=.naturalArithmetic .add 32 0 30 (controlLabel k 14 (by decide)) := by
  have h := level_program_control k (controlLabel k 13 (by decide)) (by change 13<200 ∨ (1100≤13 ∧ 13<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 0 30 l) (controlLabel_ofNat k 14 (by decide)))

@[simp] theorem level_code_14 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 14 (by decide))=.naturalArithmetic .add 35 12 30 (controlLabel k 15 (by decide)) := by
  have h := level_program_control k (controlLabel k 14 (by decide)) (by change 14<200 ∨ (1100≤14 ∧ 14<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 12 30 l) (controlLabel_ofNat k 15 (by decide)))

@[simp] theorem level_code_15 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 15 (by decide))=.naturalArithmetic .add 36 3 30 (controlLabel k 300 (by decide)) := by
  have h := level_program_control k (controlLabel k 15 (by decide)) (by change 15<200 ∨ (1100≤15 ∧ 15<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 3 30 l) (controlLabel_ofNat k 300 (by decide)))

@[simp] theorem level_code_16 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 16 (by decide))=.naturalEqual 42 30 (controlLabel k 17 (by decide)) (controlLabel k 1198 (by decide)) := by
  have h := level_program_control k (controlLabel k 16 (by decide)) (by change 16<200 ∨ (1100≤16 ∧ 16<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 42 30 l r) (controlLabel_ofNat k 17 (by decide)) (controlLabel_ofNat k 1198 (by decide)))

@[simp] theorem level_code_17 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 17 (by decide))=.naturalArithmetic .add 4 40 30 (controlLabel k 18 (by decide)) := by
  have h := level_program_control k (controlLabel k 17 (by decide)) (by change 17<200 ∨ (1100≤17 ∧ 17<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 4 40 30 l) (controlLabel_ofNat k 18 (by decide)))

@[simp] theorem level_code_18 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 18 (by decide))=.naturalArithmetic .sub 5 4 3 (controlLabel k 19 (by decide)) := by
  have h := level_program_control k (controlLabel k 18 (by decide)) (by change 18<200 ∨ (1100≤18 ∧ 18<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .sub 5 4 3 l) (controlLabel_ofNat k 19 (by decide)))

@[simp] theorem level_code_19 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 19 (by decide))=.naturalEqual 5 31 (controlLabel k 20 (by decide)) (controlLabel k 30 (by decide)) := by
  have h := level_program_control k (controlLabel k 19 (by decide)) (by change 19<200 ∨ (1100≤19 ∧ 19<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 5 31 l r) (controlLabel_ofNat k 20 (by decide)) (controlLabel_ofNat k 30 (by decide)))

@[simp] theorem level_code_20 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 20 (by decide))=.naturalArithmetic .mul 32 0 3 (controlLabel k 21 (by decide)) := by
  have h := level_program_control k (controlLabel k 20 (by decide)) (by change 20<200 ∨ (1100≤20 ∧ 20<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 32 0 3 l) (controlLabel_ofNat k 21 (by decide)))

@[simp] theorem level_code_21 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 21 (by decide))=.naturalArithmetic .add 32 32 3 (controlLabel k 22 (by decide)) := by
  have h := level_program_control k (controlLabel k 21 (by decide)) (by change 21<200 ∨ (1100≤21 ∧ 21<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 32 3 l) (controlLabel_ofNat k 22 (by decide)))

@[simp] theorem level_code_22 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 22 (by decide))=.naturalArithmetic .mul 32 32 29 (controlLabel k 23 (by decide)) := by
  have h := level_program_control k (controlLabel k 22 (by decide)) (by change 22<200 ∨ (1100≤22 ∧ 22<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 32 32 29 l) (controlLabel_ofNat k 23 (by decide)))

@[simp] theorem level_code_23 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 23 (by decide))=.naturalArithmetic .add 32 32 10 (controlLabel k 24 (by decide)) := by
  have h := level_program_control k (controlLabel k 23 (by decide)) (by change 23<200 ∨ (1100≤23 ∧ 23<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 32 10 l) (controlLabel_ofNat k 24 (by decide)))

@[simp] theorem level_code_24 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 24 (by decide))=.store 32 9 (controlLabel k 26 (by decide)) := by
  have h := level_program_control k (controlLabel k 24 (by decide)) (by change 24<200 ∨ (1100≤24 ∧ 24<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 9 l) (controlLabel_ofNat k 26 (by decide)))

@[simp] theorem level_code_26 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 26 (by decide))=.naturalArithmetic .add 3 4 30 (controlLabel k 27 (by decide)) := by
  have h := level_program_control k (controlLabel k 26 (by decide)) (by change 26<200 ∨ (1100≤26 ∧ 26<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 3 4 30 l) (controlLabel_ofNat k 27 (by decide)))

@[simp] theorem level_code_27 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 27 (by decide))=.jump (controlLabel k 12 (by decide)) := by
  have h := level_program_control k (controlLabel k 27 (by decide)) (by change 27<200 ∨ (1100≤27 ∧ 27<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 12 (by decide)))

@[simp] theorem level_code_30 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 30 (by decide))=.naturalArithmetic .add 35 5 30 (controlLabel k 31 (by decide)) := by
  have h := level_program_control k (controlLabel k 30 (by decide)) (by change 30<200 ∨ (1100≤30 ∧ 30<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 5 30 l) (controlLabel_ofNat k 31 (by decide)))

@[simp] theorem level_code_31 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 31 (by decide))=.naturalArithmetic .add 36 5 30 (controlLabel k 32 (by decide)) := by
  have h := level_program_control k (controlLabel k 31 (by decide)) (by change 31<200 ∨ (1100≤31 ∧ 31<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 5 30 l) (controlLabel_ofNat k 32 (by decide)))

@[simp] theorem level_code_32 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 32 (by decide))=.naturalArithmetic .add 37 9 30 (controlLabel k 33 (by decide)) := by
  have h := level_program_control k (controlLabel k 32 (by decide)) (by change 32<200 ∨ (1100≤32 ∧ 32<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 9 30 l) (controlLabel_ofNat k 33 (by decide)))

@[simp] theorem level_code_33 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 33 (by decide))=.naturalArithmetic .add 38 14 30 (controlLabel k 34 (by decide)) := by
  have h := level_program_control k (controlLabel k 33 (by decide)) (by change 33<200 ∨ (1100≤33 ∧ 33<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 38 14 30 l) (controlLabel_ofNat k 34 (by decide)))

@[simp] theorem level_code_34 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 34 (by decide))=.naturalArithmetic .add 39 0 30 (controlLabel k 35 (by decide)) := by
  have h := level_program_control k (controlLabel k 34 (by decide)) (by change 34<200 ∨ (1100≤34 ∧ 34<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 39 0 30 l) (controlLabel_ofNat k 35 (by decide)))

@[simp] theorem level_code_35 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 35 (by decide))=.naturalArithmetic .add 40 5 30 (controlLabel k 36 (by decide)) := by
  have h := level_program_control k (controlLabel k 35 (by decide)) (by change 35<200 ∨ (1100≤35 ∧ 35<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 40 5 30 l) (controlLabel_ofNat k 36 (by decide)))

@[simp] theorem level_code_36 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 36 (by decide))=.naturalArithmetic .add 41 3 30 (controlLabel k 37 (by decide)) := by
  have h := level_program_control k (controlLabel k 36 (by decide)) (by change 36<200 ∨ (1100≤36 ∧ 36<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 41 3 30 l) (controlLabel_ofNat k 37 (by decide)))

@[simp] theorem level_code_37 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 37 (by decide))=.naturalArithmetic .add 42 3 30 (controlLabel k 38 (by decide)) := by
  have h := level_program_control k (controlLabel k 37 (by decide)) (by change 37<200 ∨ (1100≤37 ∧ 37<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 42 3 30 l) (controlLabel_ofNat k 38 (by decide)))

@[simp] theorem level_code_38 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 38 (by decide))=.naturalArithmetic .add 43 30 30 (controlLabel k 39 (by decide)) := by
  have h := level_program_control k (controlLabel k 38 (by decide)) (by change 38<200 ∨ (1100≤38 ∧ 38<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 43 30 30 l) (controlLabel_ofNat k 39 (by decide)))

@[simp] theorem level_code_39 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 39 (by decide))=.naturalArithmetic .add 44 30 30 (controlLabel k 40 (by decide)) := by
  have h := level_program_control k (controlLabel k 39 (by decide)) (by change 39<200 ∨ (1100≤39 ∧ 39<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 44 30 30 l) (controlLabel_ofNat k 40 (by decide)))

@[simp] theorem level_code_40 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 40 (by decide))=.natural 24 0 (controlLabel k 330 (by decide)) := by
  have h := level_program_control k (controlLabel k 40 (by decide)) (by change 40<200 ∨ (1100≤40 ∧ 40<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 24 0 l) (controlLabel_ofNat k 330 (by decide)))

@[simp] theorem level_code_41 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 41 (by decide))=.naturalArithmetic .mul 32 3 29 (controlLabel k 42 (by decide)) := by
  have h := level_program_control k (controlLabel k 41 (by decide)) (by change 41<200 ∨ (1100≤41 ∧ 41<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 32 3 29 l) (controlLabel_ofNat k 42 (by decide)))

@[simp] theorem level_code_42 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 42 (by decide))=.naturalArithmetic .mul 32 32 29 (controlLabel k 43 (by decide)) := by
  have h := level_program_control k (controlLabel k 42 (by decide)) (by change 42<200 ∨ (1100≤42 ∧ 42<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 32 32 29 l) (controlLabel_ofNat k 43 (by decide)))

@[simp] theorem level_code_43 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 43 (by decide))=.naturalArithmetic .add 32 32 13 (controlLabel k 44 (by decide)) := by
  have h := level_program_control k (controlLabel k 43 (by decide)) (by change 43<200 ∨ (1100≤43 ∧ 43<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 32 13 l) (controlLabel_ofNat k 44 (by decide)))

@[simp] theorem level_code_44 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 44 (by decide))=.load 0 32 (controlLabel k 45 (by decide)) := by
  have h := level_program_control k (controlLabel k 44 (by decide)) (by change 44<200 ∨ (1100≤44 ∧ 44<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 0 32 l) (controlLabel_ofNat k 45 (by decide)))

@[simp] theorem level_code_45 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 45 (by decide))=.naturalArithmetic .add 32 32 31 (controlLabel k 46 (by decide)) := by
  have h := level_program_control k (controlLabel k 45 (by decide)) (by change 45<200 ∨ (1100≤45 ∧ 45<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 32 31 l) (controlLabel_ofNat k 46 (by decide)))

@[simp] theorem level_code_46 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 46 (by decide))=.load 1 32 (controlLabel k 47 (by decide)) := by
  have h := level_program_control k (controlLabel k 46 (by decide)) (by change 46<200 ∨ (1100≤46 ∧ 46<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 1 32 l) (controlLabel_ofNat k 47 (by decide)))

@[simp] theorem level_code_47 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 47 (by decide))=.naturalArithmetic .add 32 32 31 (controlLabel k 48 (by decide)) := by
  have h := level_program_control k (controlLabel k 47 (by decide)) (by change 47<200 ∨ (1100≤47 ∧ 47<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 32 31 l) (controlLabel_ofNat k 48 (by decide)))

@[simp] theorem level_code_48 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 48 (by decide))=.load 2 32 (controlLabel k 49 (by decide)) := by
  have h := level_program_control k (controlLabel k 48 (by decide)) (by change 48<200 ∨ (1100≤48 ∧ 48<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 2 32 l) (controlLabel_ofNat k 49 (by decide)))

@[simp] theorem level_code_49 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 49 (by decide))=.naturalArithmetic .add 32 32 31 (controlLabel k 50 (by decide)) := by
  have h := level_program_control k (controlLabel k 49 (by decide)) (by change 49<200 ∨ (1100≤49 ∧ 49<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 32 31 l) (controlLabel_ofNat k 50 (by decide)))

@[simp] theorem level_code_50 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 50 (by decide))=.load 3 32 (controlLabel k 51 (by decide)) := by
  have h := level_program_control k (controlLabel k 50 (by decide)) (by change 50<200 ∨ (1100≤50 ∧ 50<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 3 32 l) (controlLabel_ofNat k 51 (by decide)))

@[simp] theorem level_code_51 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 51 (by decide))=.naturalArithmetic .add 35 22 30 (controlLabel k 52 (by decide)) := by
  have h := level_program_control k (controlLabel k 51 (by decide)) (by change 51<200 ∨ (1100≤51 ∧ 51<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 22 30 l) (controlLabel_ofNat k 52 (by decide)))

@[simp] theorem level_code_52 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 52 (by decide))=.jump (controlLabel k 380 (by decide)) := by
  have h := level_program_control k (controlLabel k 52 (by decide)) (by change 52<200 ∨ (1100≤52 ∧ 52<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 380 (by decide)))

@[simp] theorem level_code_53 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 53 (by decide))=.naturalArithmetic .add 192 5 30 (controlLabel k 54 (by decide)) := by
  have h := level_program_control k (controlLabel k 53 (by decide)) (by change 53<200 ∨ (1100≤53 ∧ 53<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 192 5 30 l) (controlLabel_ofNat k 54 (by decide)))

@[simp] theorem level_code_54 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 54 (by decide))=.naturalArithmetic .add 193 14 30 (controlLabel k 55 (by decide)) := by
  have h := level_program_control k (controlLabel k 54 (by decide)) (by change 54<200 ∨ (1100≤54 ∧ 54<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 193 14 30 l) (controlLabel_ofNat k 55 (by decide)))

@[simp] theorem level_code_55 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 55 (by decide))=.naturalArithmetic .add 194 15 30 (controlLabel k 56 (by decide)) := by
  have h := level_program_control k (controlLabel k 55 (by decide)) (by change 55<200 ∨ (1100≤55 ∧ 55<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 194 15 30 l) (controlLabel_ofNat k 56 (by decide)))

@[simp] theorem level_code_56 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 56 (by decide))=.naturalArithmetic .add 195 16 30 (controlLabel k 57 (by decide)) := by
  have h := level_program_control k (controlLabel k 56 (by decide)) (by change 56<200 ∨ (1100≤56 ∧ 56<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 195 16 30 l) (controlLabel_ofNat k 57 (by decide)))

@[simp] theorem level_code_57 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 57 (by decide))=.naturalArithmetic .add 199 7 30 (controlLabel k 58 (by decide)) := by
  have h := level_program_control k (controlLabel k 57 (by decide)) (by change 57<200 ∨ (1100≤57 ∧ 57<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 199 7 30 l) (controlLabel_ofNat k 58 (by decide)))

@[simp] theorem level_code_58 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 58 (by decide))=.naturalArithmetic .add 200 17 30 (controlLabel k 59 (by decide)) := by
  have h := level_program_control k (controlLabel k 58 (by decide)) (by change 58<200 ∨ (1100≤58 ∧ 58<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 200 17 30 l) (controlLabel_ofNat k 59 (by decide)))

@[simp] theorem level_code_59 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 59 (by decide))=.naturalArithmetic .add 201 18 30 (controlLabel k 60 (by decide)) := by
  have h := level_program_control k (controlLabel k 59 (by decide)) (by change 59<200 ∨ (1100≤59 ∧ 59<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 201 18 30 l) (controlLabel_ofNat k 60 (by decide)))

@[simp] theorem level_code_60 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 60 (by decide))=.naturalArithmetic .add 202 19 30 (controlLabel k 61 (by decide)) := by
  have h := level_program_control k (controlLabel k 60 (by decide)) (by change 60<200 ∨ (1100≤60 ∧ 60<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 202 19 30 l) (controlLabel_ofNat k 61 (by decide)))

@[simp] theorem level_code_61 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 61 (by decide))=.naturalArithmetic .add 203 20 30 (controlLabel k 62 (by decide)) := by
  have h := level_program_control k (controlLabel k 61 (by decide)) (by change 61<200 ∨ (1100≤61 ∧ 61<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 203 20 30 l) (controlLabel_ofNat k 62 (by decide)))

@[simp] theorem level_code_62 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 62 (by decide))=.naturalArithmetic .add 204 21 30 (controlLabel k 63 (by decide)) := by
  have h := level_program_control k (controlLabel k 62 (by decide)) (by change 62<200 ∨ (1100≤62 ∧ 62<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 204 21 30 l) (controlLabel_ofNat k 63 (by decide)))

@[simp] theorem level_code_63 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 63 (by decide))=.naturalArithmetic .add 207 22 30 (controlLabel k 64 (by decide)) := by
  have h := level_program_control k (controlLabel k 63 (by decide)) (by change 63<200 ∨ (1100≤63 ∧ 63<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 207 22 30 l) (controlLabel_ofNat k 64 (by decide)))

@[simp] theorem level_code_64 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 64 (by decide))=.naturalArithmetic .add 32 26 30 (controlLabel k 65 (by decide)) := by
  have h := level_program_control k (controlLabel k 64 (by decide)) (by change 64<200 ∨ (1100≤64 ∧ 64<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 26 30 l) (controlLabel_ofNat k 65 (by decide)))

@[simp] theorem level_code_65 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 65 (by decide))=.store 32 5 (controlLabel k 66 (by decide)) := by
  have h := level_program_control k (controlLabel k 65 (by decide)) (by change 65<200 ∨ (1100≤65 ∧ 65<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 5 l) (controlLabel_ofNat k 66 (by decide)))

@[simp] theorem level_code_66 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 66 (by decide))=.load 160 32 (controlLabel k 67 (by decide)) := by
  have h := level_program_control k (controlLabel k 66 (by decide)) (by change 66<200 ∨ (1100≤66 ∧ 66<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 160 32 l) (controlLabel_ofNat k 67 (by decide)))

@[simp] theorem level_code_67 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 67 (by decide))=.store 32 10 (controlLabel k 68 (by decide)) := by
  have h := level_program_control k (controlLabel k 67 (by decide)) (by change 67<200 ∨ (1100≤67 ∧ 67<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 10 l) (controlLabel_ofNat k 68 (by decide)))

@[simp] theorem level_code_68 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 68 (by decide))=.load 161 32 (controlLabel k 69 (by decide)) := by
  have h := level_program_control k (controlLabel k 68 (by decide)) (by change 68<200 ∨ (1100≤68 ∧ 68<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 161 32 l) (controlLabel_ofNat k 69 (by decide)))

@[simp] theorem level_code_69 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 69 (by decide))=.store 32 11 (controlLabel k 70 (by decide)) := by
  have h := level_program_control k (controlLabel k 69 (by decide)) (by change 69<200 ∨ (1100≤69 ∧ 69<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 11 l) (controlLabel_ofNat k 70 (by decide)))

@[simp] theorem level_code_70 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 70 (by decide))=.load 162 32 (controlLabel k 71 (by decide)) := by
  have h := level_program_control k (controlLabel k 70 (by decide)) (by change 70<200 ∨ (1100≤70 ∧ 70<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 162 32 l) (controlLabel_ofNat k 71 (by decide)))

@[simp] theorem level_code_71 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 71 (by decide))=.store 32 12 (controlLabel k 72 (by decide)) := by
  have h := level_program_control k (controlLabel k 71 (by decide)) (by change 71<200 ∨ (1100≤71 ∧ 71<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 12 l) (controlLabel_ofNat k 72 (by decide)))

@[simp] theorem level_code_72 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 72 (by decide))=.load 163 32 (controlLabel k 73 (by decide)) := by
  have h := level_program_control k (controlLabel k 72 (by decide)) (by change 72<200 ∨ (1100≤72 ∧ 72<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 163 32 l) (controlLabel_ofNat k 73 (by decide)))

@[simp] theorem level_code_73 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 73 (by decide))=.jump (controlLabel k 1200 (by decide)) := by
  have h := level_program_control k (controlLabel k 73 (by decide)) (by change 73<200 ∨ (1100≤73 ∧ 73<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 1200 (by decide)))

@[simp] theorem level_code_74 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 74 (by decide))=.naturalEqual 198 30 (controlLabel k 75 (by decide)) (controlLabel k 1198 (by decide)) := by
  have h := level_program_control k (controlLabel k 74 (by decide)) (by change 74<200 ∨ (1100≤74 ∧ 74<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 198 30 l r) (controlLabel_ofNat k 75 (by decide)) (controlLabel_ofNat k 1198 (by decide)))

@[simp] theorem level_code_75 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 75 (by decide))=.naturalArithmetic .add 6 196 30 (controlLabel k 76 (by decide)) := by
  have h := level_program_control k (controlLabel k 75 (by decide)) (by change 75<200 ∨ (1100≤75 ∧ 75<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 6 196 30 l) (controlLabel_ofNat k 76 (by decide)))

@[simp] theorem level_code_76 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 76 (by decide))=.naturalLess 5 6 (controlLabel k 1198 (by decide)) (controlLabel k 77 (by decide)) := by
  have h := level_program_control k (controlLabel k 76 (by decide)) (by change 76<200 ∨ (1100≤76 ∧ 76<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalLess 5 6 l r) (controlLabel_ofNat k 1198 (by decide)) (controlLabel_ofNat k 77 (by decide)))

@[simp] theorem level_code_77 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 77 (by decide))=.naturalArithmetic .add 7 199 30 (controlLabel k 78 (by decide)) := by
  have h := level_program_control k (controlLabel k 77 (by decide)) (by change 77<200 ∨ (1100≤77 ∧ 77<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 7 199 30 l) (controlLabel_ofNat k 78 (by decide)))

@[simp] theorem level_code_78 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 78 (by decide))=.naturalEqual 197 30 (controlLabel k 90 (by decide)) (controlLabel k 79 (by decide)) := by
  have h := level_program_control k (controlLabel k 78 (by decide)) (by change 78<200 ∨ (1100≤78 ∧ 78<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 197 30 l r) (controlLabel_ofNat k 90 (by decide)) (controlLabel_ofNat k 79 (by decide)))

@[simp] theorem level_code_79 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 79 (by decide))=.naturalArithmetic .mul 35 5 5 (controlLabel k 80 (by decide)) := by
  have h := level_program_control k (controlLabel k 79 (by decide)) (by change 79<200 ∨ (1100≤79 ∧ 79<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 5 5 l) (controlLabel_ofNat k 80 (by decide)))

@[simp] theorem level_code_80 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 80 (by decide))=.naturalArithmetic .mul 35 35 29 (controlLabel k 81 (by decide)) := by
  have h := level_program_control k (controlLabel k 80 (by decide)) (by change 80<200 ∨ (1100≤80 ∧ 80<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 35 29 l) (controlLabel_ofNat k 81 (by decide)))

@[simp] theorem level_code_81 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 81 (by decide))=.naturalArithmetic .add 36 15 30 (controlLabel k 82 (by decide)) := by
  have h := level_program_control k (controlLabel k 81 (by decide)) (by change 81<200 ∨ (1100≤81 ∧ 81<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 15 30 l) (controlLabel_ofNat k 82 (by decide)))

@[simp] theorem level_code_82 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 82 (by decide))=.jump (controlLabel k 440 (by decide)) := by
  have h := level_program_control k (controlLabel k 82 (by decide)) (by change 82<200 ∨ (1100≤82 ∧ 82<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 440 (by decide)))

@[simp] theorem level_code_83 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 83 (by decide))=.naturalArithmetic .add 35 5 30 (controlLabel k 84 (by decide)) := by
  have h := level_program_control k (controlLabel k 83 (by decide)) (by change 83<200 ∨ (1100≤83 ∧ 83<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 5 30 l) (controlLabel_ofNat k 84 (by decide)))

@[simp] theorem level_code_84 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 84 (by decide))=.naturalArithmetic .add 36 15 30 (controlLabel k 85 (by decide)) := by
  have h := level_program_control k (controlLabel k 84 (by decide)) (by change 84<200 ∨ (1100≤84 ∧ 84<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 15 30 l) (controlLabel_ofNat k 85 (by decide)))

@[simp] theorem level_code_85 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 85 (by decide))=.naturalArithmetic .add 37 5 31 (controlLabel k 86 (by decide)) := by
  have h := level_program_control k (controlLabel k 85 (by decide)) (by change 85<200 ∨ (1100≤85 ∧ 85<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 5 31 l) (controlLabel_ofNat k 86 (by decide)))

@[simp] theorem level_code_86 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 86 (by decide))=.naturalArithmetic .mul 37 37 29 (controlLabel k 87 (by decide)) := by
  have h := level_program_control k (controlLabel k 86 (by decide)) (by change 86<200 ∨ (1100≤86 ∧ 86<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 37 37 29 l) (controlLabel_ofNat k 87 (by decide)))

@[simp] theorem level_code_87 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 87 (by decide))=.jump (controlLabel k 460 (by decide)) := by
  have h := level_program_control k (controlLabel k 87 (by decide)) (by change 87<200 ∨ (1100≤87 ∧ 87<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 460 (by decide)))

@[simp] theorem level_code_90 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 90 (by decide))=.naturalArithmetic .add 35 5 30 (controlLabel k 91 (by decide)) := by
  have h := level_program_control k (controlLabel k 90 (by decide)) (by change 90<200 ∨ (1100≤90 ∧ 90<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 5 30 l) (controlLabel_ofNat k 91 (by decide)))

@[simp] theorem level_code_91 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 91 (by decide))=.naturalArithmetic .add 36 5 30 (controlLabel k 92 (by decide)) := by
  have h := level_program_control k (controlLabel k 91 (by decide)) (by change 91<200 ∨ (1100≤91 ∧ 91<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 5 30 l) (controlLabel_ofNat k 92 (by decide)))

@[simp] theorem level_code_92 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 92 (by decide))=.naturalArithmetic .add 37 15 30 (controlLabel k 93 (by decide)) := by
  have h := level_program_control k (controlLabel k 92 (by decide)) (by change 92<200 ∨ (1100≤92 ∧ 92<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 15 30 l) (controlLabel_ofNat k 93 (by decide)))

@[simp] theorem level_code_93 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 93 (by decide))=.naturalArithmetic .add 38 10 30 (controlLabel k 94 (by decide)) := by
  have h := level_program_control k (controlLabel k 93 (by decide)) (by change 93<200 ∨ (1100≤93 ∧ 93<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 38 10 30 l) (controlLabel_ofNat k 94 (by decide)))

@[simp] theorem level_code_94 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 94 (by decide))=.naturalArithmetic .add 39 5 30 (controlLabel k 95 (by decide)) := by
  have h := level_program_control k (controlLabel k 94 (by decide)) (by change 94<200 ∨ (1100≤94 ∧ 94<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 39 5 30 l) (controlLabel_ofNat k 95 (by decide)))

@[simp] theorem level_code_95 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 95 (by decide))=.naturalArithmetic .add 40 0 30 (controlLabel k 96 (by decide)) := by
  have h := level_program_control k (controlLabel k 95 (by decide)) (by change 95<200 ∨ (1100≤95 ∧ 95<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 40 0 30 l) (controlLabel_ofNat k 96 (by decide)))

@[simp] theorem level_code_96 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 96 (by decide))=.naturalArithmetic .add 41 30 30 (controlLabel k 97 (by decide)) := by
  have h := level_program_control k (controlLabel k 96 (by decide)) (by change 96<200 ∨ (1100≤96 ∧ 96<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 41 30 30 l) (controlLabel_ofNat k 97 (by decide)))

@[simp] theorem level_code_97 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 97 (by decide))=.naturalArithmetic .add 42 30 30 (controlLabel k 98 (by decide)) := by
  have h := level_program_control k (controlLabel k 97 (by decide)) (by change 97<200 ∨ (1100≤97 ∧ 97<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 42 30 30 l) (controlLabel_ofNat k 98 (by decide)))

@[simp] theorem level_code_98 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 98 (by decide))=.naturalArithmetic .add 43 3 30 (controlLabel k 99 (by decide)) := by
  have h := level_program_control k (controlLabel k 98 (by decide)) (by change 98<200 ∨ (1100≤98 ∧ 98<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 43 3 30 l) (controlLabel_ofNat k 99 (by decide)))

@[simp] theorem level_code_99 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 99 (by decide))=.naturalArithmetic .add 44 3 30 (controlLabel k 100 (by decide)) := by
  have h := level_program_control k (controlLabel k 99 (by decide)) (by change 99<200 ∨ (1100≤99 ∧ 99<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 44 3 30 l) (controlLabel_ofNat k 100 (by decide)))

@[simp] theorem level_code_100 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 100 (by decide))=.natural 24 1 (controlLabel k 330 (by decide)) := by
  have h := level_program_control k (controlLabel k 100 (by decide)) (by change 100<200 ∨ (1100≤100 ∧ 100<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 24 1 l) (controlLabel_ofNat k 330 (by decide)))

@[simp] theorem level_code_101 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 101 (by decide))=.naturalEqual 6 30 (controlLabel k 102 (by decide)) (controlLabel k 105 (by decide)) := by
  have h := level_program_control k (controlLabel k 101 (by decide)) (by change 101<200 ∨ (1100≤101 ∧ 101<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 6 30 l r) (controlLabel_ofNat k 102 (by decide)) (controlLabel_ofNat k 105 (by decide)))

@[simp] theorem level_code_102 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 102 (by decide))=.natural 36 0 (controlLabel k 103 (by decide)) := by
  have h := level_program_control k (controlLabel k 102 (by decide)) (by change 102<200 ∨ (1100≤102 ∧ 102<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 36 0 l) (controlLabel_ofNat k 103 (by decide)))

@[simp] theorem level_code_103 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 103 (by decide))=.natural 25 0 (controlLabel k 104 (by decide)) := by
  have h := level_program_control k (controlLabel k 103 (by decide)) (by change 103<200 ∨ (1100≤103 ∧ 103<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 25 0 l) (controlLabel_ofNat k 104 (by decide)))

@[simp] theorem level_code_104 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 104 (by decide))=.naturalArithmetic .add 38 3 30 (controlLabel k 140 (by decide)) := by
  have h := level_program_control k (controlLabel k 104 (by decide)) (by change 104<200 ∨ (1100≤104 ∧ 104<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 38 3 30 l) (controlLabel_ofNat k 140 (by decide)))

@[simp] theorem level_code_105 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 105 (by decide))=.naturalEqual 6 5 (controlLabel k 106 (by decide)) (controlLabel k 110 (by decide)) := by
  have h := level_program_control k (controlLabel k 105 (by decide)) (by change 105<200 ∨ (1100≤105 ∧ 105<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 6 5 l r) (controlLabel_ofNat k 106 (by decide)) (controlLabel_ofNat k 110 (by decide)))

@[simp] theorem level_code_106 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 106 (by decide))=.natural 36 1 (controlLabel k 107 (by decide)) := by
  have h := level_program_control k (controlLabel k 106 (by decide)) (by change 106<200 ∨ (1100≤106 ∧ 106<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 36 1 l) (controlLabel_ofNat k 107 (by decide)))

@[simp] theorem level_code_107 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 107 (by decide))=.natural 25 0 (controlLabel k 104 (by decide)) := by
  have h := level_program_control k (controlLabel k 107 (by decide)) (by change 107<200 ∨ (1100≤107 ∧ 107<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 25 0 l) (controlLabel_ofNat k 104 (by decide)))

@[simp] theorem level_code_110 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 110 (by decide))=.naturalArithmetic .mul 32 3 29 (controlLabel k 111 (by decide)) := by
  have h := level_program_control k (controlLabel k 110 (by decide)) (by change 110<200 ∨ (1100≤110 ∧ 110<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 32 3 29 l) (controlLabel_ofNat k 111 (by decide)))

@[simp] theorem level_code_111 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 111 (by decide))=.naturalArithmetic .mul 32 32 29 (controlLabel k 112 (by decide)) := by
  have h := level_program_control k (controlLabel k 111 (by decide)) (by change 111<200 ∨ (1100≤111 ∧ 111<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 32 32 29 l) (controlLabel_ofNat k 112 (by decide)))

@[simp] theorem level_code_112 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 112 (by decide))=.naturalArithmetic .add 37 13 32 (controlLabel k 113 (by decide)) := by
  have h := level_program_control k (controlLabel k 112 (by decide)) (by change 112<200 ∨ (1100≤112 ∧ 112<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 13 32 l) (controlLabel_ofNat k 113 (by decide)))

@[simp] theorem level_code_113 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 113 (by decide))=.naturalArithmetic .add 32 3 6 (controlLabel k 114 (by decide)) := by
  have h := level_program_control k (controlLabel k 113 (by decide)) (by change 113<200 ∨ (1100≤113 ∧ 113<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 3 6 l) (controlLabel_ofNat k 114 (by decide)))

@[simp] theorem level_code_114 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 114 (by decide))=.naturalArithmetic .mul 32 32 29 (controlLabel k 115 (by decide)) := by
  have h := level_program_control k (controlLabel k 114 (by decide)) (by change 114<200 ∨ (1100≤114 ∧ 114<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 32 32 29 l) (controlLabel_ofNat k 115 (by decide)))

@[simp] theorem level_code_115 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 115 (by decide))=.naturalArithmetic .mul 32 32 29 (controlLabel k 116 (by decide)) := by
  have h := level_program_control k (controlLabel k 115 (by decide)) (by change 115<200 ∨ (1100≤115 ∧ 115<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 32 32 29 l) (controlLabel_ofNat k 116 (by decide)))

@[simp] theorem level_code_116 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 116 (by decide))=.naturalArithmetic .add 38 13 32 (controlLabel k 117 (by decide)) := by
  have h := level_program_control k (controlLabel k 116 (by decide)) (by change 116<200 ∨ (1100≤116 ∧ 116<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 38 13 32 l) (controlLabel_ofNat k 117 (by decide)))

@[simp] theorem level_code_117 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 117 (by decide))=.naturalArithmetic .add 35 31 30 (controlLabel k 118 (by decide)) := by
  have h := level_program_control k (controlLabel k 117 (by decide)) (by change 117<200 ∨ (1100≤117 ∧ 117<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 31 30 l) (controlLabel_ofNat k 118 (by decide)))

@[simp] theorem level_code_118 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 118 (by decide))=.naturalArithmetic .add 36 29 30 (controlLabel k 119 (by decide)) := by
  have h := level_program_control k (controlLabel k 118 (by decide)) (by change 118<200 ∨ (1100≤118 ∧ 118<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 29 30 l) (controlLabel_ofNat k 119 (by decide)))

@[simp] theorem level_code_119 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 119 (by decide))=.naturalArithmetic .add 39 29 30 (controlLabel k 120 (by decide)) := by
  have h := level_program_control k (controlLabel k 119 (by decide)) (by change 119<200 ∨ (1100≤119 ∧ 119<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 39 29 30 l) (controlLabel_ofNat k 120 (by decide)))

@[simp] theorem level_code_120 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 120 (by decide))=.naturalArithmetic .add 40 29 30 (controlLabel k 121 (by decide)) := by
  have h := level_program_control k (controlLabel k 120 (by decide)) (by change 120<200 ∨ (1100≤120 ∧ 120<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 40 29 30 l) (controlLabel_ofNat k 121 (by decide)))

@[simp] theorem level_code_121 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 121 (by decide))=.naturalArithmetic .add 41 30 30 (controlLabel k 122 (by decide)) := by
  have h := level_program_control k (controlLabel k 121 (by decide)) (by change 121<200 ∨ (1100≤121 ∧ 121<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 41 30 30 l) (controlLabel_ofNat k 122 (by decide)))

@[simp] theorem level_code_122 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 122 (by decide))=.naturalArithmetic .add 42 30 30 (controlLabel k 123 (by decide)) := by
  have h := level_program_control k (controlLabel k 122 (by decide)) (by change 122<200 ∨ (1100≤122 ∧ 122<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 42 30 30 l) (controlLabel_ofNat k 123 (by decide)))

@[simp] theorem level_code_123 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 123 (by decide))=.naturalArithmetic .add 43 30 30 (controlLabel k 124 (by decide)) := by
  have h := level_program_control k (controlLabel k 123 (by decide)) (by change 123<200 ∨ (1100≤123 ∧ 123<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 43 30 30 l) (controlLabel_ofNat k 124 (by decide)))

@[simp] theorem level_code_124 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 124 (by decide))=.naturalArithmetic .add 44 30 30 (controlLabel k 125 (by decide)) := by
  have h := level_program_control k (controlLabel k 124 (by decide)) (by change 124<200 ∨ (1100≤124 ∧ 124<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 44 30 30 l) (controlLabel_ofNat k 125 (by decide)))

@[simp] theorem level_code_125 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 125 (by decide))=.natural 24 2 (controlLabel k 330 (by decide)) := by
  have h := level_program_control k (controlLabel k 125 (by decide)) (by change 125<200 ∨ (1100≤125 ∧ 125<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 24 2 l) (controlLabel_ofNat k 330 (by decide)))

@[simp] theorem level_code_126 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 126 (by decide))=.natural 36 1 (controlLabel k 127 (by decide)) := by
  have h := level_program_control k (controlLabel k 126 (by decide)) (by change 126<200 ∨ (1100≤126 ∧ 126<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 36 1 l) (controlLabel_ofNat k 127 (by decide)))

@[simp] theorem level_code_127 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 127 (by decide))=.natural 25 1 (controlLabel k 128 (by decide)) := by
  have h := level_program_control k (controlLabel k 127 (by decide)) (by change 127<200 ∨ (1100≤127 ∧ 127<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 25 1 l) (controlLabel_ofNat k 128 (by decide)))

@[simp] theorem level_code_128 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 128 (by decide))=.naturalArithmetic .add 38 3 30 (controlLabel k 140 (by decide)) := by
  have h := level_program_control k (controlLabel k 128 (by decide)) (by change 128<200 ∨ (1100≤128 ∧ 128<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 38 3 30 l) (controlLabel_ofNat k 140 (by decide)))

@[simp] theorem level_code_140 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 140 (by decide))=.naturalArithmetic .add 35 22 30 (controlLabel k 141 (by decide)) := by
  have h := level_program_control k (controlLabel k 140 (by decide)) (by change 140<200 ∨ (1100≤140 ∧ 140<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 22 30 l) (controlLabel_ofNat k 141 (by decide)))

@[simp] theorem level_code_141 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 141 (by decide))=.naturalArithmetic .add 37 13 30 (controlLabel k 142 (by decide)) := by
  have h := level_program_control k (controlLabel k 141 (by decide)) (by change 141<200 ∨ (1100≤141 ∧ 141<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 13 30 l) (controlLabel_ofNat k 142 (by decide)))

@[simp] theorem level_code_142 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 142 (by decide))=.jump (controlLabel k 400 (by decide)) := by
  have h := level_program_control k (controlLabel k 142 (by decide)) (by change 142<200 ∨ (1100≤142 ∧ 142<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 400 (by decide)))

@[simp] theorem level_code_143 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 143 (by decide))=.naturalEqual 25 30 (controlLabel k 26 (by decide)) (controlLabel k 144 (by decide)) := by
  have h := level_program_control k (controlLabel k 143 (by decide)) (by change 143<200 ∨ (1100≤143 ∧ 143<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 25 30 l r) (controlLabel_ofNat k 26 (by decide)) (controlLabel_ofNat k 144 (by decide)))

@[simp] theorem level_code_144 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 144 (by decide))=.naturalEqual 25 31 (controlLabel k 145 (by decide)) (controlLabel k 148 (by decide)) := by
  have h := level_program_control k (controlLabel k 144 (by decide)) (by change 144<200 ∨ (1100≤144 ∧ 144<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 25 31 l r) (controlLabel_ofNat k 145 (by decide)) (controlLabel_ofNat k 148 (by decide)))

@[simp] theorem level_code_145 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 145 (by decide))=.natural 36 0 (controlLabel k 146 (by decide)) := by
  have h := level_program_control k (controlLabel k 145 (by decide)) (by change 145<200 ∨ (1100≤145 ∧ 145<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 36 0 l) (controlLabel_ofNat k 146 (by decide)))

@[simp] theorem level_code_146 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 146 (by decide))=.natural 25 2 (controlLabel k 147 (by decide)) := by
  have h := level_program_control k (controlLabel k 146 (by decide)) (by change 146<200 ∨ (1100≤146 ∧ 146<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 25 2 l) (controlLabel_ofNat k 147 (by decide)))

@[simp] theorem level_code_147 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 147 (by decide))=.naturalArithmetic .add 38 3 6 (controlLabel k 140 (by decide)) := by
  have h := level_program_control k (controlLabel k 147 (by decide)) (by change 147<200 ∨ (1100≤147 ∧ 147<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 38 3 6 l) (controlLabel_ofNat k 140 (by decide)))

@[simp] theorem level_code_148 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 148 (by decide))=.naturalArithmetic .add 35 11 30 (controlLabel k 149 (by decide)) := by
  have h := level_program_control k (controlLabel k 148 (by decide)) (by change 148<200 ∨ (1100≤148 ∧ 148<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 11 30 l) (controlLabel_ofNat k 149 (by decide)))

@[simp] theorem level_code_149 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 149 (by decide))=.naturalArithmetic .add 36 3 30 (controlLabel k 150 (by decide)) := by
  have h := level_program_control k (controlLabel k 149 (by decide)) (by change 149<200 ∨ (1100≤149 ∧ 149<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 3 30 l) (controlLabel_ofNat k 150 (by decide)))

@[simp] theorem level_code_150 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 150 (by decide))=.naturalArithmetic .add 37 6 30 (controlLabel k 430 (by decide)) := by
  have h := level_program_control k (controlLabel k 150 (by decide)) (by change 150<200 ∨ (1100≤150 ∧ 150<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 6 30 l) (controlLabel_ofNat k 430 (by decide)))

@[simp] theorem level_code_151 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 151 (by decide))=.naturalArithmetic .add 8 8 31 (controlLabel k 26 (by decide)) := by
  have h := level_program_control k (controlLabel k 151 (by decide)) (by change 151<200 ∨ (1100≤151 ∧ 151<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 8 8 31 l) (controlLabel_ofNat k 26 (by decide)))

@[simp] theorem level_code_190 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 190 (by decide))=.naturalEqual 24 30 (controlLabel k 41 (by decide)) (controlLabel k 191 (by decide)) := by
  have h := level_program_control k (controlLabel k 190 (by decide)) (by change 190<200 ∨ (1100≤190 ∧ 190<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 24 30 l r) (controlLabel_ofNat k 41 (by decide)) (controlLabel_ofNat k 191 (by decide)))

@[simp] theorem level_code_191 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 191 (by decide))=.naturalEqual 24 31 (controlLabel k 101 (by decide)) (controlLabel k 126 (by decide)) := by
  have h := level_program_control k (controlLabel k 191 (by decide)) (by change 191<200 ∨ (1100≤191 ∧ 191<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 24 31 l r) (controlLabel_ofNat k 101 (by decide)) (controlLabel_ofNat k 126 (by decide)))

@[simp] theorem level_code_1100 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1100 (by decide))=.naturalArithmetic .mul 35 0 0 (controlLabel k 1101 (by decide)) := by
  have h := level_program_control k (controlLabel k 1100 (by decide)) (by change 1100<200 ∨ (1100≤1100 ∧ 1100<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 0 0 l) (controlLabel_ofNat k 1101 (by decide)))

@[simp] theorem level_code_1101 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1101 (by decide))=.naturalArithmetic .mul 35 35 29 (controlLabel k 1102 (by decide)) := by
  have h := level_program_control k (controlLabel k 1101 (by decide)) (by change 1101<200 ∨ (1100≤1101 ∧ 1101<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 35 29 l) (controlLabel_ofNat k 1102 (by decide)))

@[simp] theorem level_code_1102 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1102 (by decide))=.naturalArithmetic .add 36 10 30 (controlLabel k 1103 (by decide)) := by
  have h := level_program_control k (controlLabel k 1102 (by decide)) (by change 1102<200 ∨ (1100≤1102 ∧ 1102<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 10 30 l) (controlLabel_ofNat k 1103 (by decide)))

@[simp] theorem level_code_1103 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1103 (by decide))=.naturalArithmetic .add 32 26 30 (controlLabel k 1104 (by decide)) := by
  have h := level_program_control k (controlLabel k 1103 (by decide)) (by change 1103<200 ∨ (1100≤1103 ∧ 1103<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 26 30 l) (controlLabel_ofNat k 1104 (by decide)))

@[simp] theorem level_code_1104 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1104 (by decide))=.store 32 14 (controlLabel k 1105 (by decide)) := by
  have h := level_program_control k (controlLabel k 1104 (by decide)) (by change 1104<200 ∨ (1100≤1104 ∧ 1104<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 14 l) (controlLabel_ofNat k 1105 (by decide)))

@[simp] theorem level_code_1105 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1105 (by decide))=.load 16 32 (controlLabel k 1106 (by decide)) := by
  have h := level_program_control k (controlLabel k 1105 (by decide)) (by change 1105<200 ∨ (1100≤1105 ∧ 1105<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 16 32 l) (controlLabel_ofNat k 1106 (by decide)))

@[simp] theorem level_code_1106 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1106 (by decide))=.store 32 10 (controlLabel k 1107 (by decide)) := by
  have h := level_program_control k (controlLabel k 1106 (by decide)) (by change 1106<200 ∨ (1100≤1106 ∧ 1106<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 10 l) (controlLabel_ofNat k 1107 (by decide)))

@[simp] theorem level_code_1107 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1107 (by decide))=.load 17 32 (controlLabel k 1108 (by decide)) := by
  have h := level_program_control k (controlLabel k 1107 (by decide)) (by change 1107<200 ∨ (1100≤1107 ∧ 1107<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 17 32 l) (controlLabel_ofNat k 1108 (by decide)))

@[simp] theorem level_code_1108 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1108 (by decide))=.jump (controlLabel k 700 (by decide)) := by
  have h := level_program_control k (controlLabel k 1108 (by decide)) (by change 1108<200 ∨ (1100≤1108 ∧ 1108<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 700 (by decide)))

@[simp] theorem level_code_1109 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1109 (by decide))=.naturalEqual 41 30 (controlLabel k 1110 (by decide)) (controlLabel k 1198 (by decide)) := by
  have h := level_program_control k (controlLabel k 1109 (by decide)) (by change 1109<200 ∨ (1100≤1109 ∧ 1109<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 41 30 l r) (controlLabel_ofNat k 1110 (by decide)) (controlLabel_ofNat k 1198 (by decide)))

@[simp] theorem level_code_1110 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1110 (by decide))=.naturalArithmetic .add 32 0 30 (controlLabel k 1111 (by decide)) := by
  have h := level_program_control k (controlLabel k 1110 (by decide)) (by change 1110<200 ∨ (1100≤1110 ∧ 1110<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 0 30 l) (controlLabel_ofNat k 1111 (by decide)))

@[simp] theorem level_code_1111 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1111 (by decide))=.naturalArithmetic .add 35 54 30 (controlLabel k 1112 (by decide)) := by
  have h := level_program_control k (controlLabel k 1111 (by decide)) (by change 1111<200 ∨ (1100≤1111 ∧ 1111<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 54 30 l) (controlLabel_ofNat k 1112 (by decide)))

@[simp] theorem level_code_1112 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1112 (by decide))=.naturalArithmetic .add 36 10 30 (controlLabel k 1113 (by decide)) := by
  have h := level_program_control k (controlLabel k 1112 (by decide)) (by change 1112<200 ∨ (1100≤1112 ∧ 1112<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 10 30 l) (controlLabel_ofNat k 1113 (by decide)))

@[simp] theorem level_code_1113 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1113 (by decide))=.naturalArithmetic .add 37 55 30 (controlLabel k 800 (by decide)) := by
  have h := level_program_control k (controlLabel k 1113 (by decide)) (by change 1113<200 ∨ (1100≤1113 ∧ 1113<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 55 30 l) (controlLabel_ofNat k 800 (by decide)))

@[simp] theorem level_code_1114 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1114 (by decide))=.naturalArithmetic .mul 35 0 0 (controlLabel k 1115 (by decide)) := by
  have h := level_program_control k (controlLabel k 1114 (by decide)) (by change 1114<200 ∨ (1100≤1114 ∧ 1114<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 0 0 l) (controlLabel_ofNat k 1115 (by decide)))

@[simp] theorem level_code_1115 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1115 (by decide))=.naturalArithmetic .mul 35 35 29 (controlLabel k 1116 (by decide)) := by
  have h := level_program_control k (controlLabel k 1115 (by decide)) (by change 1115<200 ∨ (1100≤1115 ∧ 1115<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 35 29 l) (controlLabel_ofNat k 1116 (by decide)))

@[simp] theorem level_code_1116 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1116 (by decide))=.naturalArithmetic .add 36 55 30 (controlLabel k 1117 (by decide)) := by
  have h := level_program_control k (controlLabel k 1116 (by decide)) (by change 1116<200 ∨ (1100≤1116 ∧ 1116<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 55 30 l) (controlLabel_ofNat k 1117 (by decide)))

@[simp] theorem level_code_1117 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1117 (by decide))=.naturalArithmetic .add 32 26 30 (controlLabel k 1118 (by decide)) := by
  have h := level_program_control k (controlLabel k 1117 (by decide)) (by change 1117<200 ∨ (1100≤1117 ∧ 1117<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 26 30 l) (controlLabel_ofNat k 1118 (by decide)))

@[simp] theorem level_code_1118 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1118 (by decide))=.store 32 14 (controlLabel k 1119 (by decide)) := by
  have h := level_program_control k (controlLabel k 1118 (by decide)) (by change 1118<200 ∨ (1100≤1118 ∧ 1118<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 14 l) (controlLabel_ofNat k 1119 (by decide)))

@[simp] theorem level_code_1119 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1119 (by decide))=.load 16 32 (controlLabel k 1120 (by decide)) := by
  have h := level_program_control k (controlLabel k 1119 (by decide)) (by change 1119<200 ∨ (1100≤1119 ∧ 1119<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 16 32 l) (controlLabel_ofNat k 1120 (by decide)))

@[simp] theorem level_code_1120 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1120 (by decide))=.store 32 10 (controlLabel k 1121 (by decide)) := by
  have h := level_program_control k (controlLabel k 1120 (by decide)) (by change 1120<200 ∨ (1100≤1120 ∧ 1120<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 10 l) (controlLabel_ofNat k 1121 (by decide)))

@[simp] theorem level_code_1121 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1121 (by decide))=.load 17 32 (controlLabel k 1122 (by decide)) := by
  have h := level_program_control k (controlLabel k 1121 (by decide)) (by change 1121<200 ∨ (1100≤1121 ∧ 1121<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 17 32 l) (controlLabel_ofNat k 1122 (by decide)))

@[simp] theorem level_code_1122 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1122 (by decide))=.jump (controlLabel k 720 (by decide)) := by
  have h := level_program_control k (controlLabel k 1122 (by decide)) (by change 1122<200 ∨ (1100≤1122 ∧ 1122<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 720 (by decide)))

@[simp] theorem level_code_1123 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1123 (by decide))=.naturalEqual 41 30 (controlLabel k 1124 (by decide)) (controlLabel k 1198 (by decide)) := by
  have h := level_program_control k (controlLabel k 1123 (by decide)) (by change 1123<200 ∨ (1100≤1123 ∧ 1123<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 41 30 l r) (controlLabel_ofNat k 1124 (by decide)) (controlLabel_ofNat k 1198 (by decide)))

@[simp] theorem level_code_1124 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1124 (by decide))=.naturalArithmetic .add 35 0 30 (controlLabel k 1125 (by decide)) := by
  have h := level_program_control k (controlLabel k 1124 (by decide)) (by change 1124<200 ∨ (1100≤1124 ∧ 1124<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 0 30 l) (controlLabel_ofNat k 1125 (by decide)))

@[simp] theorem level_code_1125 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1125 (by decide))=.naturalArithmetic .add 36 10 30 (controlLabel k 1126 (by decide)) := by
  have h := level_program_control k (controlLabel k 1125 (by decide)) (by change 1125<200 ∨ (1100≤1125 ∧ 1125<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 10 30 l) (controlLabel_ofNat k 1126 (by decide)))

@[simp] theorem level_code_1126 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1126 (by decide))=.naturalArithmetic .add 37 56 30 (controlLabel k 540 (by decide)) := by
  have h := level_program_control k (controlLabel k 1126 (by decide)) (by change 1126<200 ∨ (1100≤1126 ∧ 1126<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 56 30 l) (controlLabel_ofNat k 540 (by decide)))

@[simp] theorem level_code_1127 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1127 (by decide))=.naturalArithmetic .add 32 0 30 (controlLabel k 1128 (by decide)) := by
  have h := level_program_control k (controlLabel k 1127 (by decide)) (by change 1127<200 ∨ (1100≤1127 ∧ 1127<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 0 30 l) (controlLabel_ofNat k 1128 (by decide)))

@[simp] theorem level_code_1128 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1128 (by decide))=.naturalArithmetic .add 35 56 30 (controlLabel k 1129 (by decide)) := by
  have h := level_program_control k (controlLabel k 1128 (by decide)) (by change 1128<200 ∨ (1100≤1128 ∧ 1128<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 56 30 l) (controlLabel_ofNat k 1129 (by decide)))

@[simp] theorem level_code_1129 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1129 (by decide))=.naturalArithmetic .add 36 9 30 (controlLabel k 1130 (by decide)) := by
  have h := level_program_control k (controlLabel k 1129 (by decide)) (by change 1129<200 ∨ (1100≤1129 ∧ 1129<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 9 30 l) (controlLabel_ofNat k 1130 (by decide)))

@[simp] theorem level_code_1130 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1130 (by decide))=.naturalArithmetic .add 37 52 30 (controlLabel k 900 (by decide)) := by
  have h := level_program_control k (controlLabel k 1130 (by decide)) (by change 1130<200 ∨ (1100≤1130 ∧ 1130<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 52 30 l) (controlLabel_ofNat k 900 (by decide)))

@[simp] theorem level_code_1131 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1131 (by decide))=.naturalArithmetic .mul 35 0 0 (controlLabel k 1132 (by decide)) := by
  have h := level_program_control k (controlLabel k 1131 (by decide)) (by change 1131<200 ∨ (1100≤1131 ∧ 1131<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 0 0 l) (controlLabel_ofNat k 1132 (by decide)))

@[simp] theorem level_code_1132 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1132 (by decide))=.naturalArithmetic .mul 35 35 29 (controlLabel k 1133 (by decide)) := by
  have h := level_program_control k (controlLabel k 1132 (by decide)) (by change 1132<200 ∨ (1100≤1132 ∧ 1132<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 35 29 l) (controlLabel_ofNat k 1133 (by decide)))

@[simp] theorem level_code_1133 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1133 (by decide))=.naturalArithmetic .add 36 52 30 (controlLabel k 1134 (by decide)) := by
  have h := level_program_control k (controlLabel k 1133 (by decide)) (by change 1133<200 ∨ (1100≤1133 ∧ 1133<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 52 30 l) (controlLabel_ofNat k 1134 (by decide)))

@[simp] theorem level_code_1134 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1134 (by decide))=.naturalArithmetic .add 32 26 30 (controlLabel k 1135 (by decide)) := by
  have h := level_program_control k (controlLabel k 1134 (by decide)) (by change 1134<200 ∨ (1100≤1134 ∧ 1134<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 26 30 l) (controlLabel_ofNat k 1135 (by decide)))

@[simp] theorem level_code_1135 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1135 (by decide))=.store 32 14 (controlLabel k 1136 (by decide)) := by
  have h := level_program_control k (controlLabel k 1135 (by decide)) (by change 1135<200 ∨ (1100≤1135 ∧ 1135<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 14 l) (controlLabel_ofNat k 1136 (by decide)))

@[simp] theorem level_code_1136 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1136 (by decide))=.load 16 32 (controlLabel k 1137 (by decide)) := by
  have h := level_program_control k (controlLabel k 1136 (by decide)) (by change 1136<200 ∨ (1100≤1136 ∧ 1136<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 16 32 l) (controlLabel_ofNat k 1137 (by decide)))

@[simp] theorem level_code_1137 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1137 (by decide))=.store 32 10 (controlLabel k 1138 (by decide)) := by
  have h := level_program_control k (controlLabel k 1137 (by decide)) (by change 1137<200 ∨ (1100≤1137 ∧ 1137<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 10 l) (controlLabel_ofNat k 1138 (by decide)))

@[simp] theorem level_code_1138 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1138 (by decide))=.load 17 32 (controlLabel k 1139 (by decide)) := by
  have h := level_program_control k (controlLabel k 1138 (by decide)) (by change 1138<200 ∨ (1100≤1138 ∧ 1138<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 17 32 l) (controlLabel_ofNat k 1139 (by decide)))

@[simp] theorem level_code_1139 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1139 (by decide))=.jump (controlLabel k 740 (by decide)) := by
  have h := level_program_control k (controlLabel k 1139 (by decide)) (by change 1139<200 ∨ (1100≤1139 ∧ 1139<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 740 (by decide)))

@[simp] theorem level_code_1140 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1140 (by decide))=.naturalEqual 41 30 (controlLabel k 1141 (by decide)) (controlLabel k 1198 (by decide)) := by
  have h := level_program_control k (controlLabel k 1140 (by decide)) (by change 1140<200 ∨ (1100≤1140 ∧ 1140<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 41 30 l r) (controlLabel_ofNat k 1141 (by decide)) (controlLabel_ofNat k 1198 (by decide)))

@[simp] theorem level_code_1141 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1141 (by decide))=.naturalArithmetic .add 32 0 30 (controlLabel k 1142 (by decide)) := by
  have h := level_program_control k (controlLabel k 1141 (by decide)) (by change 1141<200 ∨ (1100≤1141 ∧ 1141<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 0 30 l) (controlLabel_ofNat k 1142 (by decide)))

@[simp] theorem level_code_1142 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1142 (by decide))=.naturalArithmetic .add 35 52 30 (controlLabel k 1143 (by decide)) := by
  have h := level_program_control k (controlLabel k 1142 (by decide)) (by change 1142<200 ∨ (1100≤1142 ∧ 1142<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 52 30 l) (controlLabel_ofNat k 1143 (by decide)))

@[simp] theorem level_code_1143 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1143 (by decide))=.naturalArithmetic .add 36 10 30 (controlLabel k 1144 (by decide)) := by
  have h := level_program_control k (controlLabel k 1143 (by decide)) (by change 1143<200 ∨ (1100≤1143 ∧ 1143<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 10 30 l) (controlLabel_ofNat k 1144 (by decide)))

@[simp] theorem level_code_1144 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1144 (by decide))=.naturalArithmetic .add 37 53 30 (controlLabel k 1000 (by decide)) := by
  have h := level_program_control k (controlLabel k 1144 (by decide)) (by change 1144<200 ∨ (1100≤1144 ∧ 1144<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 37 53 30 l) (controlLabel_ofNat k 1000 (by decide)))

@[simp] theorem level_code_1145 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1145 (by decide))=.naturalArithmetic .mul 35 0 0 (controlLabel k 1146 (by decide)) := by
  have h := level_program_control k (controlLabel k 1145 (by decide)) (by change 1145<200 ∨ (1100≤1145 ∧ 1145<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 0 0 l) (controlLabel_ofNat k 1146 (by decide)))

@[simp] theorem level_code_1146 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1146 (by decide))=.naturalArithmetic .mul 35 35 29 (controlLabel k 1147 (by decide)) := by
  have h := level_program_control k (controlLabel k 1146 (by decide)) (by change 1146<200 ∨ (1100≤1146 ∧ 1146<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .mul 35 35 29 l) (controlLabel_ofNat k 1147 (by decide)))

@[simp] theorem level_code_1147 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1147 (by decide))=.naturalArithmetic .add 36 53 30 (controlLabel k 1148 (by decide)) := by
  have h := level_program_control k (controlLabel k 1147 (by decide)) (by change 1147<200 ∨ (1100≤1147 ∧ 1147<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 53 30 l) (controlLabel_ofNat k 1148 (by decide)))

@[simp] theorem level_code_1148 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1148 (by decide))=.naturalArithmetic .add 32 26 30 (controlLabel k 1149 (by decide)) := by
  have h := level_program_control k (controlLabel k 1148 (by decide)) (by change 1148<200 ∨ (1100≤1148 ∧ 1148<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 26 30 l) (controlLabel_ofNat k 1149 (by decide)))

@[simp] theorem level_code_1149 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1149 (by decide))=.store 32 14 (controlLabel k 1150 (by decide)) := by
  have h := level_program_control k (controlLabel k 1149 (by decide)) (by change 1149<200 ∨ (1100≤1149 ∧ 1149<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 14 l) (controlLabel_ofNat k 1150 (by decide)))

@[simp] theorem level_code_1150 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1150 (by decide))=.load 16 32 (controlLabel k 1151 (by decide)) := by
  have h := level_program_control k (controlLabel k 1150 (by decide)) (by change 1150<200 ∨ (1100≤1150 ∧ 1150<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 16 32 l) (controlLabel_ofNat k 1151 (by decide)))

@[simp] theorem level_code_1151 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1151 (by decide))=.store 32 10 (controlLabel k 1152 (by decide)) := by
  have h := level_program_control k (controlLabel k 1151 (by decide)) (by change 1151<200 ∨ (1100≤1151 ∧ 1151<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.store 32 10 l) (controlLabel_ofNat k 1152 (by decide)))

@[simp] theorem level_code_1152 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1152 (by decide))=.load 17 32 (controlLabel k 1153 (by decide)) := by
  have h := level_program_control k (controlLabel k 1152 (by decide)) (by change 1152<200 ∨ (1100≤1152 ∧ 1152<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.load 17 32 l) (controlLabel_ofNat k 1153 (by decide)))

@[simp] theorem level_code_1153 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1153 (by decide))=.jump (controlLabel k 760 (by decide)) := by
  have h := level_program_control k (controlLabel k 1153 (by decide)) (by change 1153<200 ∨ (1100≤1153 ∧ 1153<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 760 (by decide)))

@[simp] theorem level_code_1154 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1154 (by decide))=.naturalEqual 41 30 (controlLabel k 1155 (by decide)) (controlLabel k 1198 (by decide)) := by
  have h := level_program_control k (controlLabel k 1154 (by decide)) (by change 1154<200 ∨ (1100≤1154 ∧ 1154<1200); decide)
  exact h.trans (congrArg₂ (fun l r => Instruction.naturalEqual 41 30 l r) (controlLabel_ofNat k 1155 (by decide)) (controlLabel_ofNat k 1198 (by decide)))

@[simp] theorem level_code_1155 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1155 (by decide))=.naturalArithmetic .add 32 0 30 (controlLabel k 1156 (by decide)) := by
  have h := level_program_control k (controlLabel k 1155 (by decide)) (by change 1155<200 ∨ (1100≤1155 ∧ 1155<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 32 0 30 l) (controlLabel_ofNat k 1156 (by decide)))

@[simp] theorem level_code_1156 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1156 (by decide))=.naturalArithmetic .add 35 53 30 (controlLabel k 1157 (by decide)) := by
  have h := level_program_control k (controlLabel k 1156 (by decide)) (by change 1156<200 ∨ (1100≤1156 ∧ 1156<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 35 53 30 l) (controlLabel_ofNat k 1157 (by decide)))

@[simp] theorem level_code_1157 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1157 (by decide))=.naturalArithmetic .add 36 11 30 (controlLabel k 480 (by decide)) := by
  have h := level_program_control k (controlLabel k 1157 (by decide)) (by change 1157<200 ∨ (1100≤1157 ∧ 1157<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 36 11 30 l) (controlLabel_ofNat k 480 (by decide)))

@[simp] theorem level_code_1158 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1158 (by decide))=.naturalArithmetic .add 57 9 30 (controlLabel k 1159 (by decide)) := by
  have h := level_program_control k (controlLabel k 1158 (by decide)) (by change 1158<200 ∨ (1100≤1158 ∧ 1158<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 57 9 30 l) (controlLabel_ofNat k 1159 (by decide)))

@[simp] theorem level_code_1159 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1159 (by decide))=.naturalArithmetic .add 9 53 30 (controlLabel k 1160 (by decide)) := by
  have h := level_program_control k (controlLabel k 1159 (by decide)) (by change 1159<200 ∨ (1100≤1159 ∧ 1159<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 9 53 30 l) (controlLabel_ofNat k 1160 (by decide)))

@[simp] theorem level_code_1160 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1160 (by decide))=.naturalArithmetic .add 53 57 30 (controlLabel k 1161 (by decide)) := by
  have h := level_program_control k (controlLabel k 1160 (by decide)) (by change 1160<200 ∨ (1100≤1160 ∧ 1160<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 53 57 30 l) (controlLabel_ofNat k 1161 (by decide)))

@[simp] theorem level_code_1161 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1161 (by decide))=.naturalArithmetic .add 57 54 30 (controlLabel k 1162 (by decide)) := by
  have h := level_program_control k (controlLabel k 1161 (by decide)) (by change 1161<200 ∨ (1100≤1161 ∧ 1161<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 57 54 30 l) (controlLabel_ofNat k 1162 (by decide)))

@[simp] theorem level_code_1162 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1162 (by decide))=.naturalArithmetic .add 54 55 30 (controlLabel k 1163 (by decide)) := by
  have h := level_program_control k (controlLabel k 1162 (by decide)) (by change 1162<200 ∨ (1100≤1162 ∧ 1162<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 54 55 30 l) (controlLabel_ofNat k 1163 (by decide)))

@[simp] theorem level_code_1163 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1163 (by decide))=.naturalArithmetic .add 55 57 30 (controlLabel k 1164 (by decide)) := by
  have h := level_program_control k (controlLabel k 1163 (by decide)) (by change 1163<200 ∨ (1100≤1163 ∧ 1163<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.naturalArithmetic .add 55 57 30 l) (controlLabel_ofNat k 1164 (by decide)))

@[simp] theorem level_code_1164 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1164 (by decide))=.jump (controlLabel k 1199 (by decide)) := by
  have h := level_program_control k (controlLabel k 1164 (by decide)) (by change 1164<200 ∨ (1100≤1164 ∧ 1164<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.jump l) (controlLabel_ofNat k 1199 (by decide)))

@[simp] theorem level_code_1198 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1198 (by decide))=.natural 23 1 (controlLabel k 1199 (by decide)) := by
  have h := level_program_control k (controlLabel k 1198 (by decide)) (by change 1198<200 ∨ (1100≤1198 ∧ 1198<1200); decide)
  exact h.trans (congrArg (fun l => Instruction.natural 23 1 l) (controlLabel_ofNat k 1199 (by decide)))

@[simp] theorem level_code_1199 (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1199 (by decide))=.halt 30 := by
  have h := level_program_control k (controlLabel k 1199 (by decide)) (by change 1199<200 ∨ (1100≤1199 ∧ 1199<1200); decide)
  exact h

end SchurFormal.BFSLevelVM
