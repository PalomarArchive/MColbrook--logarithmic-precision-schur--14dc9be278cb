module
public import Schur.InverseSolveInnerBounds
public import Schur.InverseSolveRowControl
public import Schur.InverseSolveOuterControl
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem solve_row_start_naturals (s : MachineState solveProgram) (width ubase M : ℕ)
    (i j : Fin width) (hNat : ∀ r,s.naturals r≤M) (hw : width≤M)
    (hu : ubase+2*width*width≤M) : ∀ r,(solveRowStart s width ubase i.val j.val).naturals r≤M := by
  have flat:=flatIndex_lt i.isLt j.isLt
  have commuted : i.val*width+j.val<width*width := by simpa only [Nat.mul_comm i.val width] using flat
  have squareEq : 2*width*width=2*(width*width):=by ring
  rw [squareEq] at hu
  intro r
  simp only [solveRowStart,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem solve_divide_start_naturals (s : MachineState solveProgram) (width rbase M : ℕ)
    (i : Fin width) (hNat : ∀ r,s.naturals r≤M)
    (hr : rbase+2*width*width≤M) : ∀ r,(solveDivideStart s width rbase i.val).naturals r≤M := by
  have flat:=flatIndex_lt i.isLt i.isLt
  have squareEq : 2*width*width=2*(width*width):=by ring
  rw [squareEq] at hr
  intro r
  simp only [solveDivideStart,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem solve_store_finish_naturals (s : MachineState solveProgram) (width xbase M : ℕ)
    (i j : Fin width) (hNat : ∀ r,s.naturals r≤M) (hw : width≤M)
    (hx : xbase+2*width*width≤M) : ∀ r,(solveStoreFinish s width xbase i.val j.val).naturals r≤M := by
  have flat:=flatIndex_lt i.isLt j.isLt
  have squareEq : 2*width*width=2*(width*width):=by ring
  rw [squareEq] at hx
  intro r
  simp only [solveStoreFinish,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem solve_rejected_naturals (s : MachineState solveProgram) (M : ℕ)
    (hM : 1≤M) (hNat : ∀ r,s.naturals r≤M) : ∀ r,(solveRejected s).naturals r≤M := by
  intro r
  simp only [solveRejected,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem solve_initialize_naturals (s : MachineState solveProgram) (M : ℕ)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) : ∀ r,(solveInitialize s).naturals r≤M := by
  intro r
  simp only [solveInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem solve_column_start_naturals (s : MachineState solveProgram) (M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) : ∀ r,(solveColumnStart s).naturals r≤M := by
  intro r
  simp only [solveColumnStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem solve_column_finish_naturals (s : MachineState solveProgram) (width j M : ℕ)
    (hj : s.naturals 36=j) (hlt : j<width) (hw : width≤M)
    (hNat : ∀ r,s.naturals r≤M) : ∀ r,(solveColumnFinish s).naturals r≤M := by
  intro r
  simp only [solveColumnFinish,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem solve_control_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (M : ℕ) (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) :
    ∀ t,t≤16 → ∀ r,(runFrom solveProgram A tape s t).naturals r≤M^(2^24) := by
  have bound:=runFrom_prefix_naturals_bound A tape s M 24 hM (solve_literal_bound M hM) hNat
  intro t ht r
  exact bound t (by omega) r

end SchurFormal.InverseSolveVM
