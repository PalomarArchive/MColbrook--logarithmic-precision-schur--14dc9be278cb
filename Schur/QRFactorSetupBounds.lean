module
public import Schur.QRFactorKernel
public import Schur.QRLinkedUnitBounds
public import Schur.QRLinkedApplyBounds
public import Schur.StructuralCallBounds
public import Schur.StructuralLoopCallBounds
public section
namespace SchurFormal.QRFactorVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem bounded_nat_update {α:Type} [DecidableEq α]
    (f:α→ℕ) (i:α) (v M:ℕ) (hf:∀r,f r≤M) (hv:v≤M) :
    ∀r,(Function.update f i v) r≤M := by
  intro r
  by_cases hr:r=i
  · simpa [Function.update_apply,hr] using hv
  · simpa only [Function.update_of_ne hr] using hf r

theorem factor_initialize_naturals (s:MachineState factorProgram) (width scratch M:ℕ)
    (hm:s.naturals 48=width) (hw:s.naturals 52=scratch)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:scratch+4*width≤M) :
    ∀r,(factorInitialize s).naturals r≤M := by
  have n0:=bounded_nat_update s.naturals 60 0 M hNat (by omega)
  have n1:=bounded_nat_update _ 61 1 M n0 (by omega)
  have n2:=bounded_nat_update _ 62 2 M n1 hM
  have n3:=bounded_nat_update _ 63 0 M n2 (by omega)
  have n4:=bounded_nat_update _ 56 scratch M n3 (by omega)
  have n5:=bounded_nat_update _ 0 (width*2) M n4 (by omega)
  have n6:=bounded_nat_update _ 57 (scratch+width*2) M n5 (by omega)
  have n7:=bounded_nat_update _ 58 (scratch+width*2+width*2) M n6 (by omega)
  have n8:=bounded_nat_update _ 3 width M n7 (by omega)
  have n9:=bounded_nat_update _ 4 width M n8 (by omega)
  have n10:=bounded_nat_update _ 5 (s.naturals 49) M n9 (hNat 49)
  have n11:=bounded_nat_update _ 6 (s.naturals 50) M n10 (hNat 50)
  have n12:=bounded_nat_update _ 7 width M n11 (by omega)
  have n13:=bounded_nat_update _ 8 width M n12 (by omega)
  have n14:=bounded_nat_update _ 9 0 M n13 (by omega)
  have n15:=bounded_nat_update _ 10 0 M n14 (by omega)
  have n16:=bounded_nat_update _ 11 0 M n15 (by omega)
  have n17:=bounded_nat_update _ 12 0 M n16 (by omega)
  simpa only [factorInitialize,hm,hw] using n17

theorem factor_zero_start_naturals (s:MachineState factorProgram) (b width M:ℕ)
    (hm:s.naturals 48=width) (hNat:∀r,s.naturals r≤M) (hend:2*width*width≤M) :
    ∀r,(factorZeroStart s b).naturals r≤M := by
  intro r
  simp only [factorZeroStart,Function.update_apply,hm]
  split_ifs <;> first | nlinarith | exact hNat _

theorem factor_identity_start_naturals (s:MachineState factorProgram) (b width M:ℕ)
    (hm:s.naturals 48=width) (hNat:∀r,s.naturals r≤M) (hend:2*(width+1)≤M) :
    ∀r,(factorIdentityStart s b).naturals r≤M := by
  intro r
  simp only [factorIdentityStart,Function.update_apply,hm]
  split_ifs <;> first | omega | exact hNat _

theorem factor_loop_start_naturals (s:MachineState factorProgram) (M:ℕ)
    (hNat:∀r,s.naturals r≤M) : ∀r,(factorLoopStart s).naturals r≤M := by
  intro r
  simp only [factorLoopStart,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem factor_column_start_naturals (s:MachineState factorProgram) (M:ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(factorColumnStart s).naturals r≤M := by
  intro r
  simp only [factorColumnStart,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem factor_tail_start_naturals (s:MachineState factorProgram) (b k M:ℕ)
    (hk:s.naturals 53=k) (hNat:∀r,s.naturals r≤M) (hend:2*k≤M) :
    ∀r,(factorTailStart s b).naturals r≤M := by
  intro r
  simp only [factorTailStart,Function.update_apply,hk]
  split_ifs <;> first | omega | exact hNat _

theorem factor_unit_start_naturals (s:MachineState factorProgram) (M:ℕ)
    (hNat:∀r,s.naturals r≤M) : ∀r,(factorUnitStart s).naturals r≤M := by
  intro r
  simp only [factorUnitStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem factor_apply_start_naturals (s:MachineState factorProgram) (base j width M:ℕ)
    (hb:s.naturals 59=base) (hj:s.naturals 54=j) (hlt:j<width)
    (hNat:∀r,s.naturals r≤M) (hend:base+2*width≤M) :
    ∀r,(factorApplyStart s).naturals r≤M := by
  intro r
  simp only [factorApplyStart,Function.update_apply,hb,hj]
  split_ifs <;> first | omega | exact hNat _

theorem factor_apply_finish_naturals (s:MachineState factorProgram) (j width M:ℕ)
    (hj:s.naturals 54=j) (hlt:j<width) (hw:width≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(factorApplyFinish s).naturals r≤M := by
  intro r
  simp only [factorApplyFinish,Function.update_apply,hj]
  split_ifs <;> first | omega | exact hNat _

theorem factor_columns_start_naturals (s:MachineState factorProgram) (M:ℕ)
    (hNat:∀r,s.naturals r≤M) : ∀r,(factorColumnsStart s).naturals r≤M := by
  intro r
  simp only [factorColumnsStart,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem factor_columns_switch_naturals (s:MachineState factorProgram) (M:ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) : ∀r,(factorColumnsSwitch s).naturals r≤M := by
  intro r
  simp only [factorColumnsSwitch,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem factor_mask_start_naturals (s:MachineState factorProgram) (k width M:ℕ)
    (hk:s.naturals 53=k) (hlt:k<width) (hw:width≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(factorMaskStart s).naturals r≤M := by
  intro r
  simp only [factorMaskStart,Function.update_apply,hk]
  split_ifs <;> first | omega | exact hNat _

theorem factor_step_finish_naturals (s:MachineState factorProgram) (k width M:ℕ)
    (hk:s.naturals 53=k) (hlt:k<width) (hw:width≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(factorStepFinish s).naturals r≤M := by
  intro r
  simp only [factorStepFinish,Function.update_apply,hk]
  split_ifs <;> first | omega | exact hNat _

theorem factor_control_prefix_naturals {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (M steps:ℕ) (hsteps:steps≤64)
    (hM:2≤M) (hLiteral:NativeLiteralBound factorProgram M) (hNat:∀r,s.naturals r≤M) :
    ∀t,t≤steps → ∀r,(runFrom factorProgram A tape s t).naturals r≤M^(2^64) := by
  intro t ht r
  exact runFrom_prefix_naturals_bound A tape s M 64 hM hLiteral hNat t (by omega) r

end SchurFormal.QRFactorVM
