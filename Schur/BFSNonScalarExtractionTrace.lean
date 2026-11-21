module
public import Schur.BFSExtractionTrace
public import Schur.BFSLevelBranches
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem nonscalar_extraction_no_hook (k:LocalSplitKernel)
    (hook:Fin ((levelProgram k).extraLabels+1)) (hookBound:1200≤hook.val) {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState (levelProgram k)) (m:ℕ)
    (hpc:s.pc=controlLabel k 16 (by decide)) (hs:s.status=.running)
    (hStop:s.naturals 40=s.naturals 3+m) (hnonscalar:m≠1)
    (hflag:s.naturals 42=0) (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2):
    ∀i,i<(20*m+4)*m+22→(runFrom (levelProgram k) A tape s i).pc≠hook:=by
  let d:=boundaryDecodeAfter k s
  have size:s.naturals 40-s.naturals 3=m:=by omega
  have decode:=boundary_decode_steps k A tape s hpc hs hz h1 hflag
  have pc:d.pc=controlLabel k 30 (by decide):=by simp [d,boundaryDecodeAfter,size,hnonscalar]
  have order:d.naturals 5=m:=by simp [d,boundaryDecodeAfter,size]
  have zero:d.naturals 30=0:=by simpa [d,boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using hz
  have one:d.naturals 31=1:=by simpa [d,boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using h1
  have two:d.naturals 29=2:=by simpa [d,boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using h2
  have noDecode:∀i,i<4→(runFrom (levelProgram k) A tape s i).pc≠hook:=by
    intro i hi;interval_cases i
    all_goals simp [runFrom,transition,hpc,hs,hz,h1,hflag,naturalOperation,Fin.ext_iff] <;>omega
  have after:=extraction_no_hook k hook hookBound A tape d pc hs zero one two
  rw [order] at after
  have all:=noHook_append A tape s hook 4 ((20*m+4)*m+18) noDecode (by rw [decode];exact after)
  simpa only [Nat.add_comm 4,show (20*m+4)*m+18+4=(20*m+4)*m+22 by omega] using all

theorem nonscalar_extraction_trace_zero {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState actualLevelProgram) (m wordBits:ℕ)
    (hpc:s.pc=controlLabel actualLocalSplitKernel 16 (by decide)) (hs:s.status=.running)
    (hStop:s.naturals 40=s.naturals 3+m) (hnonscalar:m≠1)
    (hflag:s.naturals 42=0) (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2):
    traceSum levelDescriptorCharge A tape s ((20*m+4)*m+22)=0 ∧
      traceAll (levelDescriptorFits wordBits cap) A tape s ((20*m+4)*m+22):=by
  have avoid:=nonscalar_extraction_no_hook actualLocalSplitKernel 4419
    (by change 1200≤4419;decide) A tape s m hpc hs hStop hnonscalar hflag hz h1 h2
  exact ⟨traceSum_zero_of_no_hook 4419 192 196 A tape s _ avoid,
    traceAll_fits_of_no_hook 4419 192 196 wordBits A tape s _ avoid⟩

#print axioms nonscalar_extraction_no_hook
#print axioms nonscalar_extraction_trace_zero
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
