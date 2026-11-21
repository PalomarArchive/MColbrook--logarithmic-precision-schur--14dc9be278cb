module
public import Schur.BFSNumericalMarkerTotal
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem numerical_normal_source_flag {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (m : ℕ)
    (hpc : s.pc=controlLabel k 74 (by decide)) (hs : s.status=.running) (hz : s.naturals 30=0)
    (normal : (runFrom (levelProgram k) A tape s
      (numericalContinuationSteps m (s.naturals 196) (s.naturals 197) (s.naturals 198))).pc=
      controlLabel k 12 (by decide)) : s.naturals 198=0 := by
  by_contra flag
  simp only [numericalContinuationSteps,if_neg flag] at normal
  rw [numerical_failure_return k A tape s hpc hs hz flag] at normal
  have different := congrArg Fin.val normal
  change (1199:ℕ)=12 at different
  omega

end SchurFormal.BFSLevelVM
