module
public import Schur.InverseSolveInner
public import Schur.InverseSolveRecurrence
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

@[expose] noncomputable def solveAccumulator (s : MachineState solveProgram) : ℂ :=
  ⟨realValue (s.reals 16),realValue (s.reals 17)⟩

@[expose] noncomputable def solveAccum (b : ℕ) (f : ℕ → ℂ × ℂ) (z : ℂ) (k : ℕ) : ℕ→ℂ
  | 0 => z
  | l+1 => solveAccum b f (roundComplex b (z-roundComplexMul b (f k).1 (f k).2)) (k+1) l

theorem solveAccum_eq_inverseAccumulate (b : ℕ) (f : ℕ → ℂ × ℂ) (z : ℂ) (k l : ℕ) :
    solveAccum b f z k l=inverseAccumulate b z (List.ofFn (fun j : Fin l => f (k+j.val))) := by
  induction l generalizing z k with
  | zero => simp [solveAccum,inverseAccumulate,inverseAccAux]
  | succ l ih =>
    rw [solveAccum,ih,List.ofFn_succ,inverseAccumulate_cons]
    simp only [Fin.val_zero,Nat.add_zero]
    congr 1
    apply congrArg List.ofFn
    funext j
    congr 1
    simp only [Fin.val_succ]
    omega

@[expose] noncomputable def solveInnerLoop (b width rbase xbase i j k : ℕ)
    (s : MachineState solveProgram) : ℕ→MachineState solveProgram
  | 0 => s
  | l+1 => solveInnerLoop b width rbase xbase i j (k+1)
      (solveInnerAfter s b width rbase xbase i j k) l

theorem solve_inner_loop_ready (s : MachineState solveProgram)
    (b width rbase ubase xbase i j k l : ℕ)
    (h : SolveInnerReady s b width rbase ubase xbase i j k) :
    SolveInnerReady (solveInnerLoop b width rbase xbase i j k s l)
      b width rbase ubase xbase i j (k+l) := by
  induction l generalizing s k with
  | zero => simpa only [solveInnerLoop,Nat.add_zero] using h
  | succ l ih =>
    have hr := ih (solveInnerAfter s b width rbase xbase i j k) (k+1)
      (solve_inner_ready s b width rbase ubase xbase i j k h)
    simpa only [solveInnerLoop,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr

theorem solve_inner_loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase i j k l : ℕ)
    (h : SolveInnerReady s b width rbase ubase xbase i j k) (hk : k+l≤width) :
    runFrom solveProgram A tape s (24*l)=solveInnerLoop b width rbase xbase i j k s l := by
  induction l generalizing s k with
  | zero => rfl
  | succ l ih =>
    rw [show 24*(l+1)=24+24*l by omega,Operational.runFrom_add,
      solve_inner_steps A tape s b width rbase ubase xbase i j k h (by omega)]
    exact ih _ (k+1) (solve_inner_ready s b width rbase ubase xbase i j k h) (by omega)

theorem solve_inner_loop_metadata (s : MachineState solveProgram)
    (b width rbase xbase i j k l : ℕ) :
    (solveInnerLoop b width rbase xbase i j k s l).memory=s.memory ∧
      (solveInnerLoop b width rbase xbase i j k s l).precision=s.precision ∧
      (solveInnerLoop b width rbase xbase i j k s l).usedBits=s.usedBits := by
  induction l generalizing s k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ l ih => exact ih _ (k+1)

theorem solve_inner_loop_natural (s : MachineState solveProgram)
    (b width rbase xbase i j k l : ℕ)
    (r : Fin 48) (h39 : r≠39) (h43 : r≠43) (h44 : r≠44) (h46 : r≠46) :
    (solveInnerLoop b width rbase xbase i j k s l).naturals r=s.naturals r := by
  induction l generalizing s k with
  | zero => rfl
  | succ l ih =>
    rw [solveInnerLoop,ih,solve_inner_natural s b width rbase xbase i j k r h39 h43 h44 h46]

theorem solve_inner_loop_value (s : MachineState solveProgram)
    (b width rbase xbase i j k l : ℕ) :
    solveAccumulator (solveInnerLoop b width rbase xbase i j k s l)=
      solveAccum b (fun q => (memoryComplex s.memory rbase width i q,
        memoryComplex s.memory xbase width q j)) (solveAccumulator s) k l := by
  induction l generalizing s k with
  | zero => rfl
  | succ l ih =>
    rw [solveInnerLoop,ih]
    change solveAccum b (fun q => (memoryComplex s.memory rbase width i q,
      memoryComplex s.memory xbase width q j))
      (solveAccumulator (solveInnerAfter s b width rbase xbase i j k)) (k+1) l=_
    unfold solveAccumulator
    rw [solve_inner_value]
    rfl

end SchurFormal.InverseSolveVM
