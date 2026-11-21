module
public import Schur.NativeSqrtProgram
public section
namespace SchurFormal.NativeSqrt
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem first_terminal_index (u : ℕ) (hu : 0 < u) :
    ∃ k : ℕ, k ≤ Nat.log2 u+1 ∧
      (brackets u k).2-(brackets u k).1 ≤ 1 ∧
      ∀ j < k, 1 < (brackets u j).2-(brackets u j).1 := by
  have hex : ∃ k : ℕ, (brackets u k).2-(brackets u k).1 ≤ 1 :=
    ⟨Nat.log2 u+1,brackets_terminal u hu⟩
  refine ⟨Nat.find hex,Nat.find_min' hex (brackets_terminal u hu),Nat.find_spec hex,?_⟩
  intro j hj
  have hh := Nat.find_min hex hj
  omega

@[expose] def sqrtAfter (u : ℕ) (s : MachineState sqrtProgram) :
    ℕ → MachineState sqrtProgram
  | 0 => sqrtInitialize s u
  | k+1 => sqrtIteration (sqrtAfter u s k) u (brackets u k).1 (brackets u k).2

theorem sqrtAfter_ready (s : MachineState sqrtProgram) (u k : ℕ)
    (hs : s.status = .running) (hu : s.naturals 3 = u) :
    (∀ j < k, 1 < (brackets u j).2-(brackets u j).1) →
      SqrtReady (sqrtAfter u s k) u (brackets u k).1 (brackets u k).2 := by
  induction k with
  | zero => intro hb; exact sqrt_initialize_ready s u hs hu
  | succ k ih =>
    intro hb
    have hp := ih (fun j hj => hb j (by omega))
    exact sqrt_iteration_ready (sqrtAfter u s k) u _ _ hp (hb k (by omega))

theorem sqrt_loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u k : ℕ)
    (hs : s.status = .running) (hu : s.naturals 3 = u) :
    (∀ j < k, 1 < (brackets u j).2-(brackets u j).1) →
      runFrom sqrtProgram A tape (sqrtInitialize s u) (8*k) = sqrtAfter u s k := by
  induction k with
  | zero => intro hb; rfl
  | succ k ih =>
    intro hb
    have hloop := ih (fun j hj => hb j (by omega))
    have hready := sqrtAfter_ready s u k hs hu (fun j hj => hb j (by omega))
    rw [Nat.mul_succ,runFrom_add,hloop]
    exact sqrt_iteration_steps A tape (sqrtAfter u s k) u _ _ hready (hb k (by omega))

theorem sqrtAfter_frame (s : MachineState sqrtProgram) (u k : ℕ) :
    (sqrtAfter u s k).reals = s.reals ∧
      (sqrtAfter u s k).memory = s.memory ∧
      (sqrtAfter u s k).precision = s.precision ∧
      (sqrtAfter u s k).usedBits = s.usedBits := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ k ih => exact ih

theorem sqrtAfter_native_frame (s : MachineState sqrtProgram) (u k : ℕ)
    (i : Fin (sqrtProgram.extraNaturals+3)) (hi : i.val < 4) :
    (sqrtAfter u s k).naturals i = s.naturals i := by
  induction k with
  | zero => simp [sqrtAfter,sqrtInitialize,Function.update_apply,sqrtProgram,Fin.ext_iff] <;> split_ifs <;> omega
  | succ k ih =>
    dsimp only [sqrtAfter,sqrtIteration]
    split <;> simp [Function.update_apply,sqrtProgram,Fin.ext_iff] <;> split_ifs <;> omega

theorem sqrt_evaluate_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u : ℕ) (hu0 : 0 < u)
    (hpc : s.pc = 0) (hs : s.status = .running) (hu : s.naturals 3 = u) :
    ∃ k : ℕ, ∃ final : MachineState sqrtProgram,
      k ≤ Nat.log2 u+1 ∧
      runFrom sqrtProgram A tape s (8*k+7) = final ∧
      final.status = .running ∧ final.pc = 14 ∧
      final.naturals 5 = SelectorVM.ceilingSqrt u ∧
      final.memory = s.memory ∧ final.precision = s.precision ∧
      final.usedBits = s.usedBits := by
  obtain ⟨k,hk,hstop,hbefore⟩ := first_terminal_index u hu0
  let final := sqrtReturn (sqrtAfter u s k) (brackets u k).1 (brackets u k).2
  have hr := sqrtAfter_ready s u k hs hu hbefore
  have hv := terminal_bracket_value u _ _ (brackets_valid u hu0 k) hstop
  have hframe := sqrtAfter_frame s u k
  refine ⟨k,final,hk,?_,hr.status,rfl,?_,hframe.2.1,hframe.2.2.1,hframe.2.2.2⟩
  · rw [show 8*k+7 = 5+8*k+2 by omega,runFrom_add,runFrom_add,
      sqrt_initialize_steps A tape s u hpc hs hu,
      sqrt_loop_steps A tape s u k hs hu hbefore,
      sqrt_return_steps A tape (sqrtAfter u s k) u _ _ hr hstop]
  · change Function.update (sqrtAfter u s k).naturals 11
      ((brackets u k).2-(brackets u k).1) 5 = _
    simpa only [Function.update_of_ne (by decide : (5 : Fin 12) ≠ 11),hv] using hr.upper

end SchurFormal.NativeSqrt
