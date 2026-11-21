module
public import Schur.QRFactorIdentityCall
public import Schur.ExactRepresentation
public import Schur.MatrixMultiplyKernel
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem projector_diagonal_address_bound (m base j : ℕ) (hj : j<m) :
    base≤base+2*(m+1)*j ∧ base+2*(m+1)*j<base+2*m*m := by
  constructor
  · omega
  · have hm : 1≤m:=by omega
    have hmul:=Nat.mul_le_mul_left (m+1) (show j+1≤m by omega)
    nlinarith

theorem projector_diagonal_outside (m base a : ℕ) (ha : a<base ∨ base+2*m*m≤a) :
    ¬∃j,j<m ∧ a=base+2*(m+1)*j := by
  rintro ⟨j,hj,rfl⟩
  have h:=projector_diagonal_address_bound m base j hj
  omega

theorem projector_memory_matrix_before {m : ℕ}
    (before after : ℕ→BinaryFloat) (base cut : ℕ)
    (hEnd : base+2*m*m≤cut) (hmem : ∀a,a<cut→after a=before a) :
    memoryMatrix m base after=memoryMatrix m base before := by
  ext i j
  have ha:=address_bounds (base:=base) i.isLt j.isLt
  apply Complex.ext
  · change realValue (after (address base m i.val j.val))=_
    rw [hmem _ (by omega)]
    rfl
  · change realValue (after (address base m i.val j.val+1))=_
    rw [hmem _ (by omega)]
    rfl

theorem projector_zero_value (b : ℕ) : realValue (roundBits b 0)=0 := by
  simp [roundBits,realValue,floatZero]

theorem projector_one_value (b : ℕ) (hb : 2≤b) : realValue (roundBits b 1)=1 := by
  simpa using roundBits_exact_powerTwo b hb 0

theorem projector_half_value (b : ℕ) (hb : 2≤b) : realValue (roundBits b (1/2))=1/2 := by
  simpa using roundBits_exact_powerTwo b hb (-1)

end SchurFormal.LocalSplitVM
