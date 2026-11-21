module
public import Schur.QRApplyLiteralBounds
public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem bounded_nat_update {α : Type} [DecidableEq α] (f : α→ℕ) (i : α) (v M : ℕ)
    (h : ∀ r,f r≤M) (hv : v≤M) : ∀ r,(Function.update f i v) r≤M := by
  intro r
  by_cases hr : r=i
  · simpa [Function.update_apply,hr] using hv
  · simpa only [Function.update_of_ne hr] using h r

theorem apply_initialize_naturals (s : MachineState applyProgram) (width work M : ℕ)
    (hm : s.naturals 32=width) (hw : s.naturals 35=work)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : applyWorkspaceEnd width work+1≤M) :
    ∀ r,(applyInitialize s).naturals r≤M := by
  have hwidth : width≤M := by rw [← hm];exact hNat 32
  have hwbase : work≤M := by rw [← hw];exact hNat 35
  have hvec : s.naturals 33≤M := hNat 33
  have hstride : 2*width≤M := by unfold applyWorkspaceEnd applyOutBase applyRightBase at hend;omega
  have hsquare : 2*width*width≤M := by unfold applyWorkspaceEnd applyOutBase applyRightBase at hend;omega
  have hright : applyRightBase width work≤M := by unfold applyWorkspaceEnd applyOutBase at hend;omega
  have hout : applyOutBase width work≤M := by unfold applyWorkspaceEnd at hend;omega
  have he : applyWorkspaceEnd width work≤M := by omega
  have n40 := bounded_nat_update s.naturals 40 0 M hNat (by omega)
  have n41 := bounded_nat_update _ 41 1 M n40 (by omega)
  have n42 := bounded_nat_update _ 42 2 M n41 hM
  have n43 := bounded_nat_update _ 43 (2*width) M n42 hstride
  have n36 := bounded_nat_update _ 36 (applyRightBase width work) M n43 hright
  have n44 := bounded_nat_update _ 44 (2*width*width) M n36 hsquare
  have n37 := bounded_nat_update _ 37 (applyOutBase width work) M n44 hout
  have n38 := bounded_nat_update _ 38 (applyWorkspaceEnd width work) M n37 he
  have n3 := bounded_nat_update _ 3 width M n38 hwidth
  have n4 := bounded_nat_update _ 4 (s.naturals 33) M n3 hvec
  have n5 := bounded_nat_update _ 5 2 M n4 hM
  have n6 := bounded_nat_update _ 6 work M n5 hwbase
  have n7 := bounded_nat_update _ 7 2 M n6 hM
  have n8 := bounded_nat_update _ 8 1 M n7 (by omega)
  simpa only [applyInitialize,hm,hw] using n8

theorem applyYStart_naturals (s : MachineState applyProgram) (M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) : ∀ r,(applyYStart s).naturals r≤M := by
  intro r
  simp only [applyYStart,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem applyDotStart_naturals (s : MachineState applyProgram) (M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) : ∀ r,(applyDotStart s).naturals r≤M := by
  intro r
  simp only [applyDotStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem applyCoefficientStart_naturals (s : MachineState applyProgram) (M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) : ∀ r,(applyCoefficientStart s).naturals r≤M := hNat

theorem applyAxpyStart_naturals (s : MachineState applyProgram) (M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) : ∀ r,(applyAxpyStart s).naturals r≤M := by
  intro r
  simp only [applyAxpyStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem applyCopyStart_naturals (s : MachineState applyProgram) (M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) : ∀ r,(applyCopyStart s).naturals r≤M := by
  intro r
  simp only [applyCopyStart,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem applyFinish_naturals (s : MachineState applyProgram) (M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) : ∀ r,(applyFinish s).naturals r≤M := hNat

theorem apply_control_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState applyProgram) (M : ℕ) (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) :
    ∀ t,t≤32 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32) :=
  runFrom_prefix_naturals_bound A tape s M 32 hM (apply_literal_bound M hM) hNat

end SchurFormal.QRApplyVM
