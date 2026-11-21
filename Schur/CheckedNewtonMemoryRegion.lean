module
public import Schur.CheckedNewtonCalls
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.QRFactorVM
set_option autoImplicit false

@[expose] def NewtonMemoryOutside (m ybase rbase ubase xbase scratch a : ℕ) : Prop :=
  (a<ybase ∨ ybase+2*m*m≤a) ∧ (a<rbase ∨ rbase+2*m*m≤a) ∧
  (a<ubase ∨ ubase+2*m*m≤a) ∧ (a<xbase ∨ xbase+2*m*m≤a) ∧
  FactorScratchOutside m scratch a

theorem memoryOutside_of_before (m ybase rbase ubase xbase scratch a : ℕ)
    (hyr : ybase≤rbase) (hru : rbase≤ubase) (hux : ubase≤xbase) (hus : ubase≤scratch)
    (ha : a<ybase) : NewtonMemoryOutside m ybase rbase ubase xbase scratch a :=
  ⟨Or.inl ha,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩

theorem memoryOutside_of_after (m ybase rbase ubase xbase scratch last a : ℕ)
    (hy : ybase+2*m*m≤last) (hr : rbase+2*m*m≤last) (hu : ubase+2*m*m≤last)
    (hx : xbase+2*m*m≤last)
    (hs : QRApplyVM.applyWorkspaceEnd m (factorApplyWork m scratch)≤last)
    (ha : last≤a) : NewtonMemoryOutside m ybase rbase ubase xbase scratch a :=
  ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩

#print axioms memoryOutside_of_before
#print axioms memoryOutside_of_after
end SchurFormal.CheckedNewtonVM
