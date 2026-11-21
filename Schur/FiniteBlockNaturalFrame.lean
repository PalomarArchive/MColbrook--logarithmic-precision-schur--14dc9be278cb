module
public import Schur.RegisterFrame
public import Schur.FiniteBlockLinker
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem renameInstruction_no_natural_write {R N L K R' N' L' K' : ℕ}
    (er : Fin R↪Fin R') (en : Fin N↪Fin N') (el : Fin L↪Fin L') (ek : Fin K↪Fin K')
    (instruction : Instruction R N L K) (reg : Fin N')
    (hout : ∀j,en j≠reg) : ¬writesNatural (renameInstruction er en el ek instruction) reg := by
  cases instruction <;> simp only [renameInstruction,writesNatural,not_false_eq_true]
  all_goals intro heq; exact hout _ heq.symm

theorem blockBody_no_natural_write {shape : ProgramShape} (b : FiniteBlock shape)
    (reg : Fin (shape.extraNaturals+3)) (hout : ∀j,b.naturals j≠reg)
    (pc : Fin (b.source.extraLabels+1)) : ¬writesNatural (blockBody b pc) reg := by
  unfold blockBody
  split
  · simp [writesNatural]
  · exact renameInstruction_no_natural_write b.reals b.naturals b.labels b.literals _ reg hout

theorem linkedCode_no_natural_write {shape : ProgramShape}
    (fallback : Fin (shape.extraLabels+1)→ShapeCode shape) (blocks : List (FiniteBlock shape))
    (reg : Fin (shape.extraNaturals+3)) (hfallback : ∀pc,¬writesNatural (fallback pc) reg)
    (hblocks : ∀b∈blocks,∀j,b.naturals j≠reg) (pc : Fin (shape.extraLabels+1)) :
    ¬writesNatural (linkedCode fallback blocks pc) reg := by
  induction blocks with
  | nil=>exact hfallback pc
  | cons b bs ih=>
    have hb := hblocks b (by simp)
    have hbs : ∀c∈bs,∀j,c.naturals j≠reg := fun c hc=>hblocks c (by simp [hc])
    cases hi : inverseLabel b.labels pc with
    | none=>simpa only [linkedCode,blockCodeAt,hi,Option.map_none,Option.getD_none] using ih hbs
    | some j=>
      simpa only [linkedCode,blockCodeAt,hi,Option.map_some,Option.getD_some] using
        blockBody_no_natural_write b reg hb j

end SchurFormal.Operational
