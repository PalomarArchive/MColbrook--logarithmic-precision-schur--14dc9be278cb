module

public import Schur.ProgramEmbedding

public section

namespace SchurFormal.Operational

set_option autoImplicit false

@[expose] def writesNatural {R N L K : ℕ} (instruction : Instruction R N L K)
    (reg : Fin N) : Prop :=
  match instruction with
  | .natural dst _ _ | .naturalArithmetic _ dst _ _ _ => reg = dst
  | _ => False

@[expose] def writesReal {R N L K : ℕ} (instruction : Instruction R N L K)
    (reg : Fin R) : Prop :=
  match instruction with
  | .literal dst _ _ | .copy dst _ _ | .arithmetic _ dst _ _ _
  | .squareRoot dst _ _ | .castNatural dst _ _ | .matrixInput dst _ _
  | .load dst _ _ => reg = dst
  | _ => False

theorem transition_natural_frame {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (reg : Fin (P.extraNaturals + 3))
    (h : ¬ writesNatural (P.code s.pc) reg) :
    (transition P A tape s).naturals reg = s.naturals reg := by
  classical
  cases hs : s.status <;> cases hi : P.code s.pc <;> cases hp : s.precision <;>
    simp_all [transition, writesNatural]
  all_goals split <;> simp_all

theorem transition_real_frame {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (reg : Fin P.realRegisters)
    (h : ¬ writesReal (P.code s.pc) reg) :
    (transition P A tape s).reals reg = s.reals reg := by
  classical
  cases hs : s.status <;> cases hi : P.code s.pc <;> cases hp : s.precision <;>
    simp_all [transition, writesReal]
  all_goals split <;> simp_all

theorem runFrom_natural_frame {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (reg : Fin (P.extraNaturals + 3)) (steps : ℕ)
    (h : ∀ k < steps, ¬ writesNatural (P.code (runFrom P A tape s k).pc) reg) :
    (runFrom P A tape s steps).naturals reg = s.naturals reg := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    change (transition P A tape (runFrom P A tape s k)).naturals reg = _
    rw [transition_natural_frame A tape _ reg (h k (by omega))]
    exact ih (fun j hj => h j (by omega))

theorem runFrom_real_frame {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (reg : Fin P.realRegisters) (steps : ℕ)
    (h : ∀ k < steps, ¬ writesReal (P.code (runFrom P A tape s k).pc) reg) :
    (runFrom P A tape s steps).reals reg = s.reals reg := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    change (transition P A tape (runFrom P A tape s k)).reals reg = _
    rw [transition_real_frame A tape _ reg (h k (by omega))]
    exact ih (fun j hj => h j (by omega))

@[expose] def writesMemory {P : Program}
    (s : MachineState P)
    (instruction : Instruction P.realRegisters (P.extraNaturals + 3)
      (P.extraLabels + 1) P.literals) (address : ℕ) : Prop :=
  match instruction with
  | .store reg _ _ => address = s.naturals reg
  | _ => False

theorem transition_memory_frame {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (address : ℕ)
    (h : ¬ writesMemory s (P.code s.pc) address) :
    (transition P A tape s).memory address = s.memory address := by
  classical
  cases hs : s.status <;> cases hi : P.code s.pc <;> cases hp : s.precision <;>
    simp_all [transition, writesMemory]
  all_goals split <;> simp_all

theorem runFrom_memory_frame {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (address steps : ℕ)
    (h : ∀ k < steps, ¬ writesMemory (runFrom P A tape s k)
      (P.code (runFrom P A tape s k).pc) address) :
    (runFrom P A tape s steps).memory address = s.memory address := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    change (transition P A tape (runFrom P A tape s k)).memory address = _
    rw [transition_memory_frame A tape _ address (h k (by omega))]
    exact ih (fun j hj => h j (by omega))

end SchurFormal.Operational
