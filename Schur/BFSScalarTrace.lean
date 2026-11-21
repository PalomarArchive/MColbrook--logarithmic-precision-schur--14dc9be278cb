module
public import Schur.BFSDescriptorTrace
public import Schur.BFSLevelScalarBlock
public import Schur.DescriptorNoHook
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem scalar_block_no_hook (k:LocalSplitKernel)
    (hook:Fin ((levelProgram k).extraLabels+1)) (hookBound:1200≤hook.val) {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (s:MachineState (levelProgram k))
    (hpc:s.pc=controlLabel k 16 (by decide)) (hs:s.status=.running)
    (hflag:s.naturals 42=0) (size:s.naturals 40-s.naturals 3=1)
    (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2):
    ∀i,i<11→(runFrom (levelProgram k) A tape s i).pc≠hook:=by
  intro i hi;interval_cases i
  all_goals simp [runFrom,transition,hpc,hs,hflag,size,hz,h1,h2,naturalOperation,Fin.ext_iff] <;>omega

theorem scalar_block_trace_zero {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (s:MachineState actualLevelProgram)
    (wordBits:ℕ) (hpc:s.pc=controlLabel actualLocalSplitKernel 16 (by decide)) (hs:s.status=.running)
    (hflag:s.naturals 42=0) (size:s.naturals 40-s.naturals 3=1)
    (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2):
    traceSum levelDescriptorCharge A tape s 11=0 ∧traceAll (levelDescriptorFits wordBits cap) A tape s 11:=by
  have avoid:=scalar_block_no_hook actualLocalSplitKernel 4419
    (by change 1200≤4419;decide) A tape s hpc hs hflag size hz h1 h2
  exact ⟨traceSum_zero_of_no_hook 4419 192 196 A tape s 11 avoid,
    traceAll_fits_of_no_hook 4419 192 196 wordBits A tape s 11 avoid⟩

#print axioms scalar_block_no_hook
#print axioms scalar_block_trace_zero
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
