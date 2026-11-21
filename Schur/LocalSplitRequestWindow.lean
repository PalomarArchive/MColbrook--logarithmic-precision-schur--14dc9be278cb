module
public import Schur.LocalSplitControl
public import Schur.SamplerMatrixControl
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

@[simp] theorem split_raw_code_3200 : splitProgram.code 3200=.natural 10 0 3201 := by
  have h := samplerEmbedding.code (0:Fin 450) (by change (0:Fin 450)≠449; decide)
  rw [SamplerMatrixVM.matrix_code_0] at h
  exact h
@[simp] theorem split_raw_code_3201 : splitProgram.code 3201=.natural 11 1 3202 := by
  have h := samplerEmbedding.code (1:Fin 450) (by change (1:Fin 450)≠449; decide)
  rw [SamplerMatrixVM.matrix_code_1] at h
  exact h
@[simp] theorem split_raw_code_3202 : splitProgram.code 3202=.natural 12 2 3203 := by
  have h := samplerEmbedding.code (2:Fin 450) (by change (2:Fin 450)≠449; decide)
  rw [SamplerMatrixVM.matrix_code_2] at h
  exact h
@[simp] theorem split_raw_code_3203 : splitProgram.code 3203=.natural 13 0 3204 := by
  have h := samplerEmbedding.code (3:Fin 450) (by change (3:Fin 450)≠449; decide)
  rw [SamplerMatrixVM.matrix_code_3] at h
  exact h
@[simp] theorem split_raw_code_3204 : splitProgram.code 3204=.natural 15 0 3205 := by
  have h := samplerEmbedding.code (4:Fin 450) (by change (4:Fin 450)≠449; decide)
  rw [SamplerMatrixVM.matrix_code_4] at h
  exact h
@[simp] theorem split_raw_code_3205 : splitProgram.code 3205=.naturalArithmetic .add 16 8 6 3206 := by
  have h := samplerEmbedding.code (5:Fin 450) (by change (5:Fin 450)≠449; decide)
  rw [SamplerMatrixVM.matrix_code_5] at h
  exact h
@[simp] theorem split_raw_code_3206 : splitProgram.code 3206=.naturalLess 9 16 3645 3219 := by
  have h := samplerEmbedding.code (6:Fin 450) (by change (6:Fin 450)≠449; decide)
  rw [SamplerMatrixVM.matrix_code_6] at h
  exact h

/-- This raw reservation certificate requires neither zero in register157 nor
any floating-point, storage or numerical-success premise. -/
theorem raw_request_window_reservation {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (hpc : s.pc=130) (hs : s.status=.running)
    (descriptor : (runFrom splitProgram A tape s 19).pc=3219) :
    let out:=runFrom splitProgram A tape s 19
    out.naturals 135+out.naturals 128*out.naturals 132 ≤ out.naturals 136 := by
  have accepted : ¬(s.naturals 136+s.naturals 157 <
      s.naturals 135+s.naturals 157+(s.naturals 128*s.naturals 132+s.naturals 157)) := by
    intro rejected
    simp [runFrom,transition,hpc,hs,naturalOperation,rejected] at descriptor
  have budget : s.naturals 135+s.naturals 128*s.naturals 132 ≤ s.naturals 136 := by omega
  simpa [runFrom,transition,hpc,hs,naturalOperation,accepted] using budget

theorem raw_request_window_nonfull {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (hpc : s.pc=123) (hs : s.status=.running)
    (descriptor : (runFrom splitProgram A tape s 20).pc=3219) :
    let out:=runFrom splitProgram A tape s 20
    out.naturals 135+out.naturals 128*out.naturals 132 ≤ out.naturals 136 ∧
      out.naturals 132≠out.naturals 128 := by
  have nonfull : s.naturals 132≠s.naturals 128 := by
    intro full
    simp [runFrom,transition,hpc,hs,full,split_program_return] at descriptor
  let u : MachineState splitProgram := {s with pc:=130}
  have first : runFrom splitProgram A tape s 1=u := by
    simp [runFrom,transition,hpc,hs,nonfull,u]
  have execution : runFrom splitProgram A tape s 20=runFrom splitProgram A tape u 19 := by
    rw [show 20=1+19 by decide,runFrom_add,first]
  rw [execution] at descriptor ⊢
  refine ⟨raw_request_window_reservation A tape u rfl hs descriptor,?_⟩
  simpa [runFrom,transition,u,hs,naturalOperation] using nonfull

end SchurFormal.LocalSplitVM.RequestFlow
