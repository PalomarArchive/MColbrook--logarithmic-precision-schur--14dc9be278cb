module
public import Schur.LocalSplitDescriptorUnique
public import Schur.LocalSplitControl
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

@[expose] def RequestWindow (pc : Fin 6000) : Prop :=
  (130 ≤ pc.val ∧ pc.val ≤ 141) ∨
    (3200 ≤ pc.val ∧ pc.val ≤ 3206) ∨ pc.val=3219

@[expose] def requestPredecessor (pc : Fin 6000) : ℕ :=
  if pc.val=130 then 123 else if pc.val=3200 then 141 else if pc.val=3219 then 3206 else pc.val-1

@[expose] def RequestEdge (pc next : Fin 6000) : Prop :=
  RequestWindow next → requestPredecessor next=pc.val

theorem transition_running_labels {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState P) (Safe : Fin (P.extraLabels+1) → Prop)
    (safe : InstructionLabelsSafe Safe (P.code s.pc))
    (running : (transition P A tape s).status=.running) :
    Safe (transition P A tape s).pc := by
  by_cases hs : s.status=.running
  · generalize hc : P.code s.pc=instr at safe
    cases instr <;> cases hp : s.precision <;>
      simp_all [transition,InstructionLabelsSafe]
    all_goals (try split_ifs) <;> simp_all
  · cases status : s.status <;> simp_all [transition]

theorem linkedCode_edge_safe {shape : ProgramShape}
    (fallback : Fin (shape.extraLabels+1) → ShapeCode shape)
    (blocks : List (FiniteBlock shape))
    (Edge : Fin (shape.extraLabels+1) → Fin (shape.extraLabels+1) → Prop)
    (hf : ∀pc, InstructionLabelsSafe (Edge pc) (fallback pc))
    (hb : ∀b∈blocks, ∀i,
      InstructionLabelsSafe (Edge (b.labels i)) (blockBody b i)) :
    ∀pc, InstructionLabelsSafe (Edge pc) (linkedCode fallback blocks pc) := by
  induction blocks with
  | nil => exact hf
  | cons b blocks ih =>
    intro pc
    simp only [linkedCode]
    cases lookup : blockCodeAt b pc with
    | none =>
      simp only [lookup,Option.getD_none]
      exact ih (fun c hc => hb c (by simp [hc])) pc
    | some instr =>
      simp only [lookup,Option.getD_some]
      obtain ⟨i,hi,rfl⟩ := blockCodeAt_some_witness b pc instr lookup
      rw [←hi]
      exact hb b (by simp) i

theorem fallback_request_edge (pc : Fin 6000) :
    InstructionLabelsSafe (RequestEdge pc) (splitFallback pc) := by
  unfold splitFallback
  split <;> simp_all [InstructionLabelsSafe,RequestEdge,RequestWindow,requestPredecessor,labelOffset] <;> omega

theorem block_request_edge_outside (b : FiniteBlock splitShape)
    (outside : ∀i, ¬RequestWindow (b.labels i))
    (continuation : ¬RequestWindow b.continuation)
    (i : Fin (b.source.extraLabels+1)) :
    InstructionLabelsSafe (RequestEdge (b.labels i)) (blockBody b i) := by
  unfold blockBody
  split
  · exact fun h => (continuation h).elim
  · apply renameInstruction_labels_safe
    intro j
    exact fun h => (outside j h).elim

theorem sampler_request_edge (i : Fin 450) :
    InstructionLabelsSafe (RequestEdge (samplerBlock.labels i))
      (blockBody samplerBlock i) := by
  by_cases hret : i=449
  · subst i
    change InstructionLabelsSafe (RequestEdge (samplerBlock.labels 449)) (.jump 150)
    norm_num [InstructionLabelsSafe,RequestEdge,RequestWindow]
  · have body : blockBody samplerBlock i =
        renameInstruction samplerBlock.reals samplerBlock.naturals samplerBlock.labels
          samplerBlock.literals (SamplerMatrixVM.matrixProgram.code i) := by
      change (if i=(449:Fin 450) then _ else _)=_
      rw [if_neg hret]
      rfl
    rw [body]
    by_cases hsmall : i.val < 7
    · have casesSmall : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨
          i.val=4 ∨ i.val=5 ∨ i.val=6 := by omega
      rcases casesSmall with h|h|h|h|h|h|h
      · have hi : i=(0:Fin 450) := Fin.ext h
        subst i
        rw [SamplerMatrixVM.matrix_code_0]
        change InstructionLabelsSafe (RequestEdge (samplerBlock.labels 0)) _
        simp [renameInstruction,InstructionLabelsSafe,RequestEdge,RequestWindow,
          requestPredecessor,samplerBlock,splitBlock,labelOffset]
      · have hi : i=(1:Fin 450) := Fin.ext h
        subst i
        rw [SamplerMatrixVM.matrix_code_1]
        change InstructionLabelsSafe (RequestEdge (samplerBlock.labels 1)) _
        simp [renameInstruction,InstructionLabelsSafe,RequestEdge,RequestWindow,
          requestPredecessor,samplerBlock,splitBlock,labelOffset]
      · have hi : i=(2:Fin 450) := Fin.ext h
        subst i
        rw [SamplerMatrixVM.matrix_code_2]
        change InstructionLabelsSafe (RequestEdge (samplerBlock.labels 2)) _
        simp [renameInstruction,InstructionLabelsSafe,RequestEdge,RequestWindow,
          requestPredecessor,samplerBlock,splitBlock,labelOffset]
      · have hi : i=(3:Fin 450) := Fin.ext h
        subst i
        rw [SamplerMatrixVM.matrix_code_3]
        change InstructionLabelsSafe (RequestEdge (samplerBlock.labels 3)) _
        simp [renameInstruction,InstructionLabelsSafe,RequestEdge,RequestWindow,
          requestPredecessor,samplerBlock,splitBlock,labelOffset]
      · have hi : i=(4:Fin 450) := Fin.ext h
        subst i
        rw [SamplerMatrixVM.matrix_code_4]
        change InstructionLabelsSafe (RequestEdge (samplerBlock.labels 4)) _
        simp [renameInstruction,InstructionLabelsSafe,RequestEdge,RequestWindow,
          requestPredecessor,samplerBlock,splitBlock,labelOffset]
      · have hi : i=(5:Fin 450) := Fin.ext h
        subst i
        rw [SamplerMatrixVM.matrix_code_5]
        change InstructionLabelsSafe (RequestEdge (samplerBlock.labels 5)) _
        simp [renameInstruction,InstructionLabelsSafe,RequestEdge,RequestWindow,
          requestPredecessor,samplerBlock,splitBlock,labelOffset]
      · have hi : i=(6:Fin 450) := Fin.ext h
        subst i
        rw [SamplerMatrixVM.matrix_code_6]
        change InstructionLabelsSafe (RequestEdge (samplerBlock.labels 6)) _
        simp [renameInstruction,InstructionLabelsSafe,RequestEdge,RequestWindow,
          requestPredecessor,samplerBlock,splitBlock,labelOffset]
    · by_cases hdesc : i=19
      · subst i
        simp [SamplerMatrixVM.matrix_code_19,samplerBlock,splitBlock,renameInstruction,
          InstructionLabelsSafe,RequestEdge,RequestWindow,requestPredecessor,labelOffset]
      · apply renameInstruction_labels_safe_of _ _ _ _ SamplerMatrixVM.LoopLabel
          (RequestEdge (samplerBlock.labels i))
          (fun j hj => by
            intro window
            change (130 ≤ 3200+j.val ∧ 3200+j.val ≤ 141) ∨
              (3200 ≤ 3200+j.val ∧ 3200+j.val ≤ 3206) ∨ 3200+j.val=3219 at window
            dsimp only [SamplerMatrixVM.LoopLabel] at hj
            omega)
        apply SamplerMatrixVM.matrix_program_labels_safe
        dsimp only [SamplerMatrixVM.LoopLabel]
        have not19 : i.val≠19 := by intro equal; apply hdesc; exact Fin.ext equal
        omega

end SchurFormal.LocalSplitVM.RequestFlow
