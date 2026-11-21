module
public import Schur.LocalSplitPaddingControl
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem split_sample_commit_rank {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hpc : s.pc=3649) (h : SplitThresholdContext s b p used)
    (hflag : s.naturals 15=0) (hr : s.naturals 132=r) :
    (runFrom splitProgram A tape s 6).naturals 132=r := by
  simp [runFrom,transition,hpc,sampler_return,h.status,h.precision,h.zero,hflag,hr]

theorem split_padding_prepare_rank {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hpc : s.pc=3710) (h : SplitThresholdContext s b p used)
    (hr : s.naturals 132=r) :
    (runFrom splitProgram A tape s 12).naturals 132=r := by
  simp [runFrom,transition,hpc,fillO_return,h.status,h.zero,hr]

#print axioms split_sample_commit_rank
#print axioms split_padding_prepare_rank

theorem split_padding_to_scan_rank {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hpc : s.pc=3760) (h : SplitThresholdContext s b p used)
    (hr : s.naturals 132=r) :
    (runFrom splitProgram A tape s 5).naturals 132=r := by
  simp [runFrom,transition,hpc,copyO_return,h.status,h.zero,hr]

#print axioms split_padding_to_scan_rank
end SchurFormal.LocalSplitVM
