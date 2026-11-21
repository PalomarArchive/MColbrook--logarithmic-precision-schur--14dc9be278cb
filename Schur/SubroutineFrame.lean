module

public import Schur.FiniteBlockExecution

/-! Caller registers outside a relocated subroutine's finite banks are
preserved by its actual instruction prefix. This supports fixed cache and
parameter banks without any natural-number memory or register oracle. -/

public section
namespace SchurFormal.Operational
set_option autoImplicit false

theorem renameInstruction_real_frame {R N L K R' N' L' K' : ℕ}
    (r : Fin R ↪ Fin R') (v : Fin N ↪ Fin N')
    (l : Fin L ↪ Fin L') (c : Fin K ↪ Fin K')
    (instruction : Instruction R N L K) (reg : Fin R')
    (houtside : ∀ i, r i ≠ reg) :
    ¬ writesReal (renameInstruction r v l c instruction) reg := by
  cases instruction <;> simp_all [renameInstruction, writesReal, ne_comm]

theorem renameInstruction_natural_frame {R N L K R' N' L' K' : ℕ}
    (r : Fin R ↪ Fin R') (v : Fin N ↪ Fin N')
    (l : Fin L ↪ Fin L') (c : Fin K ↪ Fin K')
    (instruction : Instruction R N L K) (reg : Fin N')
    (houtside : ∀ i, v i ≠ reg) :
    ¬ writesNatural (renameInstruction r v l c instruction) reg := by
  cases instruction <;> simp_all [renameInstruction, writesNatural, ne_comm]

theorem subroutine_real_frame {P Q : Program} (e : SubroutineEmbedding P Q)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (t : MachineState Q)
    (h : StateRelation e.toRegisterEmbedding s t) (steps : ℕ)
    (hactive : ∀ i < steps, e.active (runFrom P A tape s i).pc)
    (reg : Fin Q.realRegisters) (houtside : ∀ i, e.reals i ≠ reg) :
    (runFrom Q A tape t steps).reals reg = t.reals reg := by
  apply runFrom_real_frame
  intro k hk
  have he := runFrom_subroutine e A tape s t h k
    (fun i hi _ => hactive i (by omega))
  rw [he.1, e.code _ (hactive k hk)]
  exact renameInstruction_real_frame e.reals e.naturals e.labels e.literals
    (P.code (runFrom P A tape s k).pc) reg houtside

theorem subroutine_natural_frame {P Q : Program} (e : SubroutineEmbedding P Q)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (t : MachineState Q)
    (h : StateRelation e.toRegisterEmbedding s t) (steps : ℕ)
    (hactive : ∀ i < steps, e.active (runFrom P A tape s i).pc)
    (reg : Fin (Q.extraNaturals + 3)) (houtside : ∀ i, e.naturals i ≠ reg) :
    (runFrom Q A tape t steps).naturals reg = t.naturals reg := by
  apply runFrom_natural_frame
  intro k hk
  have he := runFrom_subroutine e A tape s t h k
    (fun i hi _ => hactive i (by omega))
  rw [he.1, e.code _ (hactive k hk)]
  exact renameInstruction_natural_frame e.reals e.naturals e.labels e.literals
    (P.code (runFrom P A tape s k).pc) reg houtside

end SchurFormal.Operational
