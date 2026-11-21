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

theorem copy_dispatch_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 190 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    : ∀i, i<2 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
  intro i hi
  interval_cases i
  all_goals simp [runFrom,transition,hpc,hs,hz,h1,h2,naturalOperation,Fin.ext_iff]
  all_goals (try split_ifs) <;> (try simp only [controlLabel,Fin.val_mk]) <;> omega

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM

#print axioms SchurFormal.BFSLevelVM.copy_dispatch_no_hook
