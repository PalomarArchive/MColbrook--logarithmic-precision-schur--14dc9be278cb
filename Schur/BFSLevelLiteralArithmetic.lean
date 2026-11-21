module
public import Schur.BFSLevelControls
public section
namespace SchurFormal.BFSLevelVM

/-- Numeral indices simplify without rewriting dependent register domains. -/
@[simp] theorem level_natural_mod (k : LocalSplitKernel) (i : ℕ) (hi : i<256) :
    i % ((levelProgram k).extraNaturals+3)=i := by
  change i % 256=i
  exact Nat.mod_eq_of_lt hi

@[simp] theorem level_real_mod (k : LocalSplitKernel) (i : ℕ) (hi : i<224) :
    i % (levelProgram k).realRegisters=i := by
  change i % 224=i
  exact Nat.mod_eq_of_lt hi

end SchurFormal.BFSLevelVM
