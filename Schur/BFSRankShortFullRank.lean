module
public import Schur.BFSRankNaturalBounds
public import Schur.BFSCellCallTrace
public import Schur.BFSGenericCopyTrace
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem full_rank_branch_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hfull : s.naturals 6=s.naturals 5) (hnonzero : s.naturals 6≠0)
    : ∀i, i<5 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
  have nonzeroOrder : s.naturals 5≠0 := fun h=>hnonzero (hfull.trans h)
  intro i hi
  interval_cases i
  all_goals simp [runFrom,transition,hpc,hs,hz,h1,h2,naturalOperation,Fin.ext_iff,hfull,hnonzero,nonzeroOrder]
  all_goals (try split_ifs) <;> omega

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM

#print axioms SchurFormal.BFSLevelVM.full_rank_branch_no_hook
