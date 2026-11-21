module
public import Schur.SamplerMatrixControl
public import Schur.ProgramLabelFlow
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] def LoopLabel (pc:Fin 450) : Prop := 7 ≤ pc.val ∧ pc.val≠19

theorem matrixFallback_labels_safe (pc:Fin 450) (hpc:LoopLabel pc) :
    InstructionLabelsSafe LoopLabel (matrixFallback pc) := by
  unfold matrixFallback
  split <;> simp_all [InstructionLabelsSafe,LoopLabel]

theorem matrix_program_labels_safe (pc:Fin 450) (hpc:LoopLabel pc) :
    InstructionLabelsSafe LoopLabel (matrixProgram.code pc) := by
  by_cases hinside:∃i,matrixEntryEmbedding.labels i=pc
  · obtain ⟨i,heq⟩:=hinside
    by_cases hi:i=410
    · subst i
      rw [←heq]
      change InstructionLabelsSafe LoopLabel (matrixProgram.code 440)
      rw [matrix_program_entry_return]
      norm_num [InstructionLabelsSafe,LoopLabel]
    · rw [←heq,matrixEntryEmbedding.code i hi]
      apply renameInstruction_labels_safe
      intro label
      change 7 ≤ 30+label.val ∧ 30+label.val≠19
      omega
  · have hcode:matrixProgram.code pc=matrixFallback pc := by
      apply SchurFormal.NativeControl.Compiler.linkedCode_fallback (shape:=matrixShape)
      intro b hb i heq
      simp only [List.mem_singleton] at hb
      subst b
      exact hinside ⟨i,heq⟩
    rw [hcode]
    exact matrixFallback_labels_safe pc hpc

theorem matrix_loop_pc_safe {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (hpc:LoopLabel s.pc) (k:ℕ) :
    LoopLabel (runFrom matrixProgram A tape s k).pc := by
  induction k with
  | zero=>exact hpc
  | succ k ih=>
    apply transition_pc_safe A tape (runFrom matrixProgram A tape s k) LoopLabel ih
    exact matrix_program_labels_safe _ ih

theorem matrix_descriptor_index {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (hstart:s.pc=0) (hs:s.status=.running)
    (k:ℕ) (hdesc:(runFrom matrixProgram A tape s k).pc=19) : k=7 := by
  by_cases hk:k<8
  · interval_cases k <;> try rfl
    all_goals simp [runFrom,transition,hstart,hs] at hdesc
  · have h8:LoopLabel (runFrom matrixProgram A tape s 8).pc := by
      rw [show (8:ℕ)=6+2 by decide,SchurFormal.Operational.runFrom_add,
        initialize_steps A tape s hstart hs]
      let u:=initialized s
      by_cases hfit:u.naturals 16 ≤ u.naturals 9
      · rw [guard_accepted_steps A tape u rfl hs hfit]
        norm_num [LoopLabel]
      · have hbad:u.naturals 9<u.naturals 16 := by omega
        rw [guard_rejected_steps A tape u rfl hs hbad]
        norm_num [LoopLabel,rejected]
    have hloop:=matrix_loop_pc_safe A tape (runFrom matrixProgram A tape s 8) h8 (k-8)
    have heq:runFrom matrixProgram A tape s k=
        runFrom matrixProgram A tape (runFrom matrixProgram A tape s 8) (k-8) := by
      nth_rw 1 [show k=8+(k-8) by omega]
      rw [SchurFormal.Operational.runFrom_add]
    rw [←heq,hdesc] at hloop
    norm_num [LoopLabel] at hloop

#print axioms matrixFallback_labels_safe
#print axioms matrix_program_labels_safe
#print axioms matrix_loop_pc_safe
#print axioms matrix_descriptor_index
end SchurFormal.SamplerMatrixVM
