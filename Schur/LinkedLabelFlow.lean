module
public import Schur.FiniteBlockLinker
public import Schur.ProgramLabelFlow
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

theorem inverseLabel_some_image {a b : ℕ} (e : Fin a ↪ Fin b) (pc : Fin b) (i : Fin a)
    (h : inverseLabel e pc=some i) : e i=pc := by
  unfold inverseLabel at h
  split at h
  · rename_i hex
    have equality:=Option.some.inj h
    rw [←equality]
    exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j=>e j=pc)) _)).2
  · simp at h

theorem blockCodeAt_some_witness {s : ProgramShape} (b : FiniteBlock s)
    (pc : Fin (s.extraLabels+1)) (instr : ShapeCode s) (h : blockCodeAt b pc=some instr) :
    ∃i,b.labels i=pc ∧ instr=blockBody b i := by
  unfold blockCodeAt at h
  cases lookup : inverseLabel b.labels pc with
  | none=>simp [lookup] at h
  | some i=>
    refine ⟨i,inverseLabel_some_image b.labels pc i lookup,?_⟩
    simpa only [lookup,Option.map_some,Option.some.injEq] using h.symm

theorem linkedCode_labels_safe {s : ProgramShape}
    (fallback : Fin (s.extraLabels+1)→ShapeCode s) (blocks : List (FiniteBlock s))
    (Safe : Fin (s.extraLabels+1)→Prop)
    (hf : ∀pc,Safe pc → InstructionLabelsSafe Safe (fallback pc))
    (hb : ∀b∈blocks,∀i,Safe (b.labels i) → InstructionLabelsSafe Safe (blockBody b i)) :
    ∀pc,Safe pc → InstructionLabelsSafe Safe (linkedCode fallback blocks pc) := by
  induction blocks with
  | nil=>exact hf
  | cons b blocks ih=>
    intro pc hpc
    simp only [linkedCode]
    cases lookup : blockCodeAt b pc with
    | none=>
      simp only [lookup,Option.getD_none]
      exact ih (fun c hc=>hb c (by simp [hc])) pc hpc
    | some instr=>
      simp only [lookup,Option.getD_some]
      obtain ⟨i,hi,rfl⟩:=blockCodeAt_some_witness b pc instr lookup
      exact hb b (by simp) i (by rw [hi];exact hpc)

theorem renameInstruction_labels_safe_of {R N L K R' N' L' K' : ℕ}
    (er : Fin R ↪ Fin R') (en : Fin N ↪ Fin N') (el : Fin L ↪ Fin L') (ek : Fin K ↪ Fin K')
    (Safe : Fin L→Prop) (Safe' : Fin L'→Prop)
    (mapSafe : ∀pc,Safe pc → Safe' (el pc)) (instr : Instruction R N L K)
    (safe : InstructionLabelsSafe Safe instr) :
    InstructionLabelsSafe Safe' (renameInstruction er en el ek instr) := by
  cases instr <;> simp_all [renameInstruction,InstructionLabelsSafe]

#print axioms inverseLabel_some_image
#print axioms blockCodeAt_some_witness
#print axioms linkedCode_labels_safe
#print axioms renameInstruction_labels_safe_of
end SchurFormal.Operational
