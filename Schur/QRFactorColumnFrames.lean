module
public import Schur.QRFactorColumns
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.QRApplyVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem factor_matrix_of_memory_eq (width base : ℕ) (initial current : ℕ→BinaryFloat)
    (h : ∀ a,base≤a → a<base+2*width*width → current a=initial a) :
    factorMemoryMatrix width current base=factorMemoryMatrix width initial base := by
  ext i j
  have hb := address_bounds (base:=base) i.isLt j.isLt
  unfold factorMemoryMatrix memoryComplex
  rw [h _ hb.1 (by omega),h _ (by omega) hb.2]

theorem factor_columns_preserves_matrix (initial current : MachineState factorProgram)
    (b width input rbase ubase scratch base count other : ℕ)
    (h : FactorColumnsInvariant initial current b width input rbase ubase scratch base count)
    (hsep : other+2*width*width≤base ∨ base+2*width*width≤other)
    (hwork : other+2*width*width≤factorApplyWork width scratch) :
    factorMemoryMatrix width current.memory other=factorMemoryMatrix width initial.memory other := by
  apply factor_matrix_of_memory_eq
  intro a hlo hhi
  apply h.memory a
  · omega
  · exact Or.inl (by omega)

theorem factor_columns_native (initial current : MachineState factorProgram)
    (b width input rbase ubase scratch base count : ℕ)
    (h : FactorColumnsInvariant initial current b width input rbase ubase scratch base count)
    (r : Fin 64) (hr : 48≤r.val) (hne : r≠54) :
    current.naturals r=initial.naturals r := h.naturals r hr hne

end SchurFormal.QRFactorVM
