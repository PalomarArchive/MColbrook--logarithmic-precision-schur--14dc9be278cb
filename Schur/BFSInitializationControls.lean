module
public import Schur.BFSInitializationLayout
public import Schur.MatrixMultiplyProgram
public section
namespace SchurFormal.BFSInitializationVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[simp] theorem initialization_extraNaturals : initializationProgram.extraNaturals=33 := rfl
@[simp] theorem initialization_extraLabels : initializationProgram.extraLabels=90 := rfl
@[simp] theorem initialization_realRegisters : initializationProgram.realRegisters=2 := rfl

@[simp] theorem initialization_code_0 : initializationProgram.code 0=.natural 12 2 1 := by
  rw [initialization_control 0 (by decide)]
  rfl

@[simp] theorem initialization_code_1 : initializationProgram.code 1=.natural 13 0 2 := by
  rw [initialization_control 1 (by decide)]
  rfl

@[simp] theorem initialization_code_2 : initializationProgram.code 2=.natural 14 1 3 := by
  rw [initialization_control 2 (by decide)]
  rfl

@[simp] theorem initialization_code_3 : initializationProgram.code 3=.naturalArithmetic .mul 19 0 0 4 := by
  rw [initialization_control 3 (by decide)]
  rfl

@[simp] theorem initialization_code_4 : initializationProgram.code 4=.naturalArithmetic .mul 19 19 12 5 := by
  rw [initialization_control 4 (by decide)]
  rfl

@[simp] theorem initialization_code_5 : initializationProgram.code 5=.naturalArithmetic .add 20 4 13 20 := by
  rw [initialization_control 5 (by decide)]
  rfl

@[simp] theorem initialization_code_6 : initializationProgram.code 6=.naturalArithmetic .add 19 0 14 7 := by
  rw [initialization_control 6 (by decide)]
  rfl

@[simp] theorem initialization_code_7 : initializationProgram.code 7=.naturalArithmetic .add 20 14 13 8 := by
  rw [initialization_control 7 (by decide)]
  rfl

@[simp] theorem initialization_code_8 : initializationProgram.code 8=.naturalArithmetic .add 21 5 13 9 := by
  rw [initialization_control 8 (by decide)]
  rfl

@[simp] theorem initialization_code_9 : initializationProgram.code 9=.naturalArithmetic .add 22 6 13 10 := by
  rw [initialization_control 9 (by decide)]
  rfl

@[simp] theorem initialization_code_10 : initializationProgram.code 10=.naturalArithmetic .add 23 14 13 11 := by
  rw [initialization_control 10 (by decide)]
  rfl

@[simp] theorem initialization_code_11 : initializationProgram.code 11=.naturalArithmetic .add 24 14 13 12 := by
  rw [initialization_control 11 (by decide)]
  rfl

@[simp] theorem initialization_code_12 : initializationProgram.code 12=.naturalArithmetic .add 25 13 13 13 := by
  rw [initialization_control 12 (by decide)]
  rfl

@[simp] theorem initialization_code_13 : initializationProgram.code 13=.naturalArithmetic .add 26 13 13 14 := by
  rw [initialization_control 13 (by decide)]
  rfl

@[simp] theorem initialization_code_14 : initializationProgram.code 14=.naturalArithmetic .add 27 13 13 15 := by
  rw [initialization_control 14 (by decide)]
  rfl

@[simp] theorem initialization_code_15 : initializationProgram.code 15=.naturalArithmetic .add 28 13 13 40 := by
  rw [initialization_control 15 (by decide)]
  rfl

@[expose] def fillSetupAfter (s : MachineState initializationProgram) (n frameBase : ℕ) :
    MachineState initializationProgram :=
  {s with
    pc := 20
    naturals := Function.update (Function.update (Function.update (Function.update
      (Function.update s.naturals 12 2) 13 0) 14 1) 19 (n*n*2)) 20 frameBase}

set_option maxRecDepth 65536 in
theorem fill_setup_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState initializationProgram) (n frameBase : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hf : s.naturals 4=frameBase) :
    runFrom initializationProgram A tape s 6=fillSetupAfter s n frameBase := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,
    naturalOperation,hpc,hs,hn,hf,fillSetupAfter]
  all_goals funext r; simp [Function.update_apply,Fin.ext_iff]
  all_goals split_ifs <;> rfl

@[expose] def snapshotConfig (n source target : ℕ) : CopyVM.Config where
  rows := n+1
  cols := 1
  source := source
  target := target
  sourceStride := 1
  targetStride := 1
  sourceRow := 0
  sourceCol := 0
  targetRow := 0
  targetCol := 0

@[expose] def copySetupAfter (s : MachineState initializationProgram) (n source target : ℕ) :
    MachineState initializationProgram :=
  {s with
    pc := 40
    naturals := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.naturals 19 (n+1)) 20 1) 21 source) 22 target) 23 1) 24 1)
      25 0) 26 0) 27 0) 28 0}

set_option maxRecDepth 65536 in
theorem copy_setup_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState initializationProgram) (n source target : ℕ)
    (hpc : s.pc=6) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hsource : s.naturals 5=source) (htarget : s.naturals 6=target)
    (hz : s.naturals 13=0) (h1 : s.naturals 14=1) :
    runFrom initializationProgram A tape s 10=copySetupAfter s n source target := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,
    naturalOperation,hpc,hs,hn,hsource,htarget,hz,h1,copySetupAfter]

theorem copy_setup_inputs (s : MachineState initializationProgram) (n source target : ℕ)
    (hs : s.status=.running) :
    CopyVM.Inputs (projectState initializationCopyEmbedding.toRegisterEmbedding 0
      (copySetupAfter s n source target)) (snapshotConfig n source target) := by
  constructor
  · exact hs
  · change (copySetupAfter s n source target).naturals 19=n+1
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (copySetupAfter s n source target).naturals 20=1
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (copySetupAfter s n source target).naturals 21=source
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (copySetupAfter s n source target).naturals 22=target
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (copySetupAfter s n source target).naturals 23=1
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (copySetupAfter s n source target).naturals 24=1
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (copySetupAfter s n source target).naturals 25=0
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (copySetupAfter s n source target).naturals 26=0
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (copySetupAfter s n source target).naturals 27=0
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (copySetupAfter s n source target).naturals 28=0
    simp [copySetupAfter,Function.update_apply,Fin.ext_iff]

end SchurFormal.BFSInitializationVM
