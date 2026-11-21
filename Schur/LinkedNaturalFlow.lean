module
public import Schur.FiniteBlockNaturalFrame
public import Schur.LinkedLabelFlow
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem linkedCode_no_natural_write_at {shape : ProgramShape}
    (fallback : Fin (shape.extraLabels+1)→ShapeCode shape) (blocks : List (FiniteBlock shape))
    (reg : Fin (shape.extraNaturals+3)) (pc : Fin (shape.extraLabels+1))
    (hfallback : ¬writesNatural (fallback pc) reg)
    (hblocks : ∀b∈blocks,∀j,b.naturals j≠reg) :
    ¬writesNatural (linkedCode fallback blocks pc) reg := by
  induction blocks with
  | nil=>exact hfallback
  | cons block blocks ih=>
    have rest : ∀b∈blocks,∀j,b.naturals j≠reg:=fun b hb=>hblocks b (by simp [hb])
    simp only [linkedCode]
    cases lookup : blockCodeAt block pc with
    | none=>simpa only [lookup,Option.getD_none] using ih rest
    | some instr=>
      simp only [lookup,Option.getD_some]
      obtain ⟨i,_,rfl⟩:=blockCodeAt_some_witness block pc instr lookup
      exact blockBody_no_natural_write block reg (hblocks block (by simp)) i

#print axioms linkedCode_no_natural_write_at
end SchurFormal.Operational
