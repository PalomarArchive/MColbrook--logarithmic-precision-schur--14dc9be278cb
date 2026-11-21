module
public import Schur.BFSRepeatProgram
public section
namespace SchurFormal.BFSRepeatVM
open SchurFormal.Operational SchurFormal.BFSLevelVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

@[expose] def repeatLabel (k : LocalSplitKernel) (i : ℕ) (hi : i≤1220) : Fin ((repeatProgram k).extraLabels+1) :=
  ⟨i,by change i<20+(1200+k.program.extraLabels)+1; omega⟩

@[simp] theorem repeatLabel_val (k : LocalSplitKernel) (i : ℕ) (hi : i≤1220) : (repeatLabel k i hi).val=i := rfl

theorem repeatLabel_ofNat (k : LocalSplitKernel) (i : ℕ) (hi : i≤1220) :
    (OfNat.ofNat i : Fin ((repeatProgram k).extraLabels+1))=repeatLabel k i hi := by
  apply Fin.ext
  change i % (20+(1200+k.program.extraLabels)+1)=i
  apply Nat.mod_eq_of_lt
  omega

@[simp] theorem repeat_natural_mod (k : LocalSplitKernel) (i : ℕ) (hi : i<256) :
    i % ((repeatProgram k).extraNaturals+3)=i := by
  change i % 256=i
  exact Nat.mod_eq_of_lt hi

@[simp] theorem repeat_code_0 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 0 (by decide))=.natural 23 0 (repeatLabel k 1 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 0 (by decide)) (by change 0<20; decide)
  exact h.trans (congrArg (fun l=>Instruction.natural 23 0 l) (repeatLabel_ofNat k 1 (by decide)))

@[simp] theorem repeat_code_1 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 1 (by decide))=.natural 29 2 (repeatLabel k 2 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 1 (by decide)) (by change 1<20; decide)
  exact h.trans (congrArg (fun l=>Instruction.natural 29 2 l) (repeatLabel_ofNat k 2 (by decide)))

@[simp] theorem repeat_code_2 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 2 (by decide))=.natural 30 0 (repeatLabel k 3 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 2 (by decide)) (by change 2<20; decide)
  exact h.trans (congrArg (fun l=>Instruction.natural 30 0 l) (repeatLabel_ofNat k 3 (by decide)))

@[simp] theorem repeat_code_3 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 3 (by decide))=.natural 31 1 (repeatLabel k 4 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 3 (by decide)) (by change 3<20; decide)
  exact h.trans (congrArg (fun l=>Instruction.natural 31 1 l) (repeatLabel_ofNat k 4 (by decide)))

@[simp] theorem repeat_code_4 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 4 (by decide))=.naturalEqual 8 0 (repeatLabel k 19 (by decide)) (repeatLabel k 5 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 4 (by decide)) (by change 4<20; decide)
  exact h.trans (congrArg₂ (fun l r=>Instruction.naturalEqual 8 0 l r) (repeatLabel_ofNat k 19 (by decide)) (repeatLabel_ofNat k 5 (by decide)))

@[simp] theorem repeat_code_5 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 5 (by decide))=.naturalLess 58 59 (repeatLabel k 6 (by decide)) (repeatLabel k 18 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 5 (by decide)) (by change 5<20; decide)
  exact h.trans (congrArg₂ (fun l r=>Instruction.naturalLess 58 59 l r) (repeatLabel_ofNat k 6 (by decide)) (repeatLabel_ofNat k 18 (by decide)))

@[simp] theorem repeat_code_6 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 6 (by decide))=.naturalArithmetic .mod 22 58 29 (repeatLabel k 7 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 6 (by decide)) (by change 6<20; decide)
  exact h.trans (congrArg (fun l=>Instruction.naturalArithmetic .mod 22 58 29 l) (repeatLabel_ofNat k 7 (by decide)))

@[simp] theorem repeat_code_7 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 7 (by decide))=.jump (repeatLabel k 20 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 7 (by decide)) (by change 7<20; decide)
  exact h.trans (congrArg (fun l=>Instruction.jump l) (repeatLabel_ofNat k 20 (by decide)))

@[simp] theorem repeat_code_10 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 10 (by decide))=.naturalEqual 23 30 (repeatLabel k 11 (by decide)) (repeatLabel k 19 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 10 (by decide)) (by change 10<20; decide)
  exact h.trans (congrArg₂ (fun l r=>Instruction.naturalEqual 23 30 l r) (repeatLabel_ofNat k 11 (by decide)) (repeatLabel_ofNat k 19 (by decide)))

@[simp] theorem repeat_code_11 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 11 (by decide))=.naturalArithmetic .add 58 58 31 (repeatLabel k 4 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 11 (by decide)) (by change 11<20; decide)
  exact h.trans (congrArg (fun l=>Instruction.naturalArithmetic .add 58 58 31 l) (repeatLabel_ofNat k 4 (by decide)))

@[simp] theorem repeat_code_18 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 18 (by decide))=.natural 23 1 (repeatLabel k 19 (by decide)) := by
  have h := repeat_program_control k (repeatLabel k 18 (by decide)) (by change 18<20; decide)
  exact h.trans (congrArg (fun l=>Instruction.natural 23 1 l) (repeatLabel_ofNat k 19 (by decide)))

@[simp] theorem repeat_code_19 (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 19 (by decide))=.halt 30 := by
  have h := repeat_program_control k (repeatLabel k 19 (by decide)) (by change 19<20; decide)
  exact h

@[simp] theorem repeat_call_return (k : LocalSplitKernel) :
    (repeatProgram k).code (repeatLabel k 1219 (by decide))=.jump (repeatLabel k 10 (by decide)) := by
  exact (repeat_level_return_code k).trans (congrArg Instruction.jump (repeatLabel_ofNat k 10 (by decide)))

end SchurFormal.BFSRepeatVM
