module
public import Schur.SamplerMatrixCall
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational SchurFormal.SamplerEntryVM
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[simp] theorem matrix_program_extraNaturals : matrixProgram.extraNaturals=61 := rfl
@[simp] theorem matrix_program_extraLabels : matrixProgram.extraLabels=449 := rfl
@[simp] theorem matrix_program_realRegisters : matrixProgram.realRegisters=32 := rfl

@[simp] theorem matrix_code_0 : matrixProgram.code 0=.natural 10 0 1 := by
  rw [matrix_program_control 0 (by decide)]
  rfl

@[simp] theorem matrix_code_1 : matrixProgram.code 1=.natural 11 1 2 := by
  rw [matrix_program_control 1 (by decide)]
  rfl

@[simp] theorem matrix_code_2 : matrixProgram.code 2=.natural 12 2 3 := by
  rw [matrix_program_control 2 (by decide)]
  rfl

@[simp] theorem matrix_code_3 : matrixProgram.code 3=.natural 13 0 4 := by
  rw [matrix_program_control 3 (by decide)]
  rfl

@[simp] theorem matrix_code_4 : matrixProgram.code 4=.natural 15 0 5 := by
  rw [matrix_program_control 4 (by decide)]
  rfl

@[simp] theorem matrix_code_5 : matrixProgram.code 5=.naturalArithmetic .add 16 8 6 6 := by
  rw [matrix_program_control 5 (by decide)]
  rfl

@[simp] theorem matrix_code_6 : matrixProgram.code 6=.naturalLess 9 16 445 19 := by
  rw [matrix_program_control 6 (by decide)]
  rfl

@[simp] theorem matrix_code_7 : matrixProgram.code 7=.naturalLess 13 6 8 448 := by
  rw [matrix_program_control 7 (by decide)]
  rfl

@[simp] theorem matrix_code_8 : matrixProgram.code 8=.naturalArithmetic .add 52 3 10 9 := by
  rw [matrix_program_control 8 (by decide)]
  rfl

@[simp] theorem matrix_code_9 : matrixProgram.code 9=.naturalArithmetic .add 53 4 10 10 := by
  rw [matrix_program_control 9 (by decide)]
  rfl

@[simp] theorem matrix_code_10 : matrixProgram.code 10=.naturalArithmetic .add 54 5 10 30 := by
  rw [matrix_program_control 10 (by decide)]
  rfl

@[simp] theorem matrix_code_11 : matrixProgram.code 11=.naturalArithmetic .add 13 13 11 7 := by
  rw [matrix_program_control 11 (by decide)]
  rfl

@[simp] theorem matrix_code_19 : matrixProgram.code 19=.jump 7 := by
  rw [matrix_program_control 19 (by decide)]
  rfl

@[simp] theorem matrix_code_441 : matrixProgram.code 441=.naturalEqual 55 10 442 445 := by
  rw [matrix_program_control 441 (by decide)]
  rfl

@[simp] theorem matrix_code_442 : matrixProgram.code 442=.naturalArithmetic .mul 14 13 12 443 := by
  rw [matrix_program_control 442 (by decide)]
  rfl

@[simp] theorem matrix_code_443 : matrixProgram.code 443=.naturalArithmetic .add 14 7 14 444 := by
  rw [matrix_program_control 443 (by decide)]
  rfl

@[simp] theorem matrix_code_444 : matrixProgram.code 444=.store 14 26 446 := by
  rw [matrix_program_control 444 (by decide)]
  rfl

@[simp] theorem matrix_code_445 : matrixProgram.code 445=.natural 15 1 449 := by
  rw [matrix_program_control 445 (by decide)]
  rfl

@[simp] theorem matrix_code_446 : matrixProgram.code 446=.naturalArithmetic .add 14 14 11 447 := by
  rw [matrix_program_control 446 (by decide)]
  rfl

@[simp] theorem matrix_code_447 : matrixProgram.code 447=.store 14 27 11 := by
  rw [matrix_program_control 447 (by decide)]
  rfl

@[simp] theorem matrix_code_448 : matrixProgram.code 448=.naturalArithmetic .add 8 16 10 449 := by
  rw [matrix_program_control 448 (by decide)]
  rfl

@[simp] theorem matrix_code_449 : matrixProgram.code 449=.halt 0 := by
  rw [matrix_program_control 449 (by decide)]
  rfl

theorem matrix_state_ext {s t:MachineState matrixProgram}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals)
    (hm:s.memory=t.memory) (hp:s.precision=t.precision)
    (hb:s.usedBits=t.usedBits) (hs:s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

@[expose] def initialized (s:MachineState matrixProgram) : MachineState matrixProgram :=
  {s with
    pc:=6
    naturals:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.naturals 10 0) 11 1) 12 2) 13 0) 15 0)
      16 (s.naturals 8+s.naturals 6)}

@[expose] def prepared (s:MachineState matrixProgram) : MachineState matrixProgram :=
  {s with
    pc:=30
    naturals:=Function.update (Function.update (Function.update s.naturals
      52 (s.naturals 3)) 53 (s.naturals 4)) 54 (s.naturals 5)}

@[expose] def stored (s:MachineState matrixProgram) (base i:ℕ) : MachineState matrixProgram :=
  {s with
    pc:=7
    naturals:=Function.update (Function.update s.naturals 14 (base+2*i+1)) 13 (i+1)
    memory:=Function.update (Function.update s.memory (base+2*i) (s.reals 26))
      (base+2*i+1) (s.reals 27)}

@[expose] def rejected (s:MachineState matrixProgram) : MachineState matrixProgram :=
  {s with pc:=449,naturals:=Function.update s.naturals 15 1}

@[expose] def completed (s:MachineState matrixProgram) : MachineState matrixProgram :=
  {s with pc:=449,naturals:=Function.update s.naturals 8 (s.naturals 16)}

theorem initialize_steps {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (hpc:s.pc=0) (hs:s.status=.running) :
    runFrom matrixProgram A tape s 6=initialized s := by
  apply matrix_state_ext
  all_goals simp [runFrom,transition,hpc,hs,initialized,naturalOperation]

theorem guard_accepted_steps {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (hpc:s.pc=6) (hs:s.status=.running)
    (hc:s.naturals 16 ≤ s.naturals 9) :
    runFrom matrixProgram A tape s 2={s with pc:=7} := by
  have hn:¬s.naturals 9<s.naturals 16 := by omega
  simp [runFrom,transition,hpc,hs,hn]

theorem guard_rejected_steps {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (hpc:s.pc=6) (hs:s.status=.running)
    (hc:s.naturals 9<s.naturals 16) :
    runFrom matrixProgram A tape s 2=rejected s := by
  simp [runFrom,transition,hpc,hs,hc,rejected]

theorem prepare_steps {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (hpc:s.pc=7) (hs:s.status=.running)
    (hi:s.naturals 13<s.naturals 6) (hz:s.naturals 10=0) :
    runFrom matrixProgram A tape s 4=prepared s := by
  apply matrix_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hi,hz,prepared,naturalOperation]

theorem complete_steps {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (hpc:s.pc=7) (hs:s.status=.running)
    (hi:s.naturals 6 ≤ s.naturals 13) (hz:s.naturals 10=0) :
    runFrom matrixProgram A tape s 2=completed s := by
  have hn:¬s.naturals 13<s.naturals 6 := by omega
  simp [runFrom,transition,hpc,hs,hn,hz,completed,naturalOperation]

theorem entry_rejected_steps {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (hpc:s.pc=440) (hs:s.status=.running)
    (hz:s.naturals 10=0) (hflag:s.naturals 55≠0) :
    runFrom matrixProgram A tape s 3=rejected s := by
  simp [runFrom,transition,hpc,hs,hz,hflag,matrix_program_entry_return,rejected]

theorem entry_stored_steps {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (base i:ℕ) (hpc:s.pc=440) (hs:s.status=.running)
    (hz:s.naturals 10=0) (hflag:s.naturals 55=0)
    (hb:s.naturals 7=base) (hi:s.naturals 13=i)
    (h1:s.naturals 11=1) (h2:s.naturals 12=2) :
    runFrom matrixProgram A tape s 8=stored s base i := by
  apply matrix_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag,hb,hi,h1,h2,
    matrix_program_entry_return,stored,naturalOperation,Nat.mul_comm]

#print axioms matrix_state_ext
#print axioms initialize_steps
#print axioms guard_accepted_steps
#print axioms guard_rejected_steps
#print axioms prepare_steps
#print axioms complete_steps
#print axioms entry_rejected_steps
#print axioms entry_stored_steps
end SchurFormal.SamplerMatrixVM
