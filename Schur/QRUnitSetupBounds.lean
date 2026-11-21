module
public import Schur.QRUnitKernel
public import Schur.QRLinkedVectorBounds
public import Schur.QRLinkedScalarBounds
public import Schur.QRLinkedNormalizeBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.QRUnitVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem unit_initialize_naturals (s : MachineState unitProgram) (b M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(unitInitialize s b).naturals r≤M := by
  intro r
  simp only [unitInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem unit_norm_middle_naturals (s : MachineState unitProgram)
    (b width src dst k M : ℕ) (hc:UnitContext s b width src dst k)
    (hk:k<width) (hNat:∀r,s.naturals r≤M) (hend:src+2*width+1≤M) :
    ∀r,(unitNormMiddle s).naturals r≤M := by
  intro r
  simp only [unitNormMiddle,Function.update_apply,hc.src,hc.leading]
  split_ifs <;> first | omega | exact hNat _

theorem unit_copy_start_naturals (s : MachineState unitProgram) (M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(unitCopyStart s).naturals r≤M := by
  intro r
  simp only [unitCopyStart,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem unit_store_leading_naturals (s : MachineState unitProgram)
    (b width src dst k M : ℕ) (hc:UnitContext s b width src dst k)
    (hk:k<width) (hNat:∀r,s.naturals r≤M) (hend:dst+2*width+1≤M) :
    ∀r,(unitStoreLeading s).naturals r≤M := by
  intro r
  simp only [unitStoreLeading,Function.update_apply,hc.dst,hc.leading]
  split_ifs <;> first | omega | exact hNat _

theorem unit_normalize_start_naturals (s : MachineState unitProgram) (M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(unitNormalizeStart s).naturals r≤M := by
  intro r
  simp only [unitNormalizeStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem unit_normalize_finish_naturals (s : MachineState unitProgram) (M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(unitNormalizeFinish s).naturals r≤M := by
  intro r
  simp only [unitNormalizeFinish,Function.update_apply]
  split_ifs <;> exact hNat _

theorem unit_control_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (M steps : ℕ) (hsteps:steps≤32)
    (hM:2≤M) (hLiteral:NativeLiteralBound unitProgram M)
    (hNat:∀r,s.naturals r≤M) :
    ∀t,t≤steps → ∀r,(runFrom unitProgram A tape s t).naturals r≤M^(2^32) := by
  intro t ht r
  exact runFrom_prefix_naturals_bound A tape s M 32 hM hLiteral hNat t (by omega) r

end SchurFormal.QRUnitVM
