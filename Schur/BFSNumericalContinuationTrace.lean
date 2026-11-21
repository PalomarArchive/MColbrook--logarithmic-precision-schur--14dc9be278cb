module
public import Schur.BFSReadyTrace
public import Schur.BFSNumericalContinuationNaturalBounds
public import Schur.BFSLevelExceptions
public import Schur.BFSDescriptorTrace
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem numerical_continuation_no_hook (k:LocalSplitKernel)
    (hook:Fin ((levelProgram k).extraLabels+1)) (hookBound:1200≤hook.val) {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (s:MachineState (levelProgram k))
    (horizontal:Bool) (hpc:s.pc=controlLabel k 74 (by decide)) (hs:s.status=.running)
    (hh:s.naturals 22=if horizontal then 1 else 0)
    (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2):
    ∀i,i<numericalContinuationSteps (s.naturals 5) (s.naturals 196) (s.naturals 197) (s.naturals 198)→
      (runFrom (levelProgram k) A tape s i).pc≠hook:=by
  by_cases flag:s.naturals 198=0
  · by_cases rank:s.naturals 196≤s.naturals 5
    · let d:=numericalDecodeAfter k s
      let identity:=decide (s.naturals 197≠0)
      have notLess:¬s.naturals 5<s.naturals 196:=Nat.not_lt.mpr rank
      have execute:=numerical_decode_steps k A tape s hpc hs hz flag rank
      have pc:d.pc=controlLabel k (if identity then 79 else 90) (by cases identity <;>decide):=by
        by_cases hi:s.naturals 197=0 <;>simp [d,numericalDecodeAfter,identity,hi]
      have d5:d.naturals 5=s.naturals 5:=by simp [d,numericalDecodeAfter,Fin.ext_iff]
      have d6:d.naturals 6=s.naturals 196:=by simp [d,numericalDecodeAfter,Fin.ext_iff]
      have dh:d.naturals 22=if horizontal then 1 else 0:=by simpa [d,numericalDecodeAfter,Fin.ext_iff] using hh
      have dr:d.naturals 6≤d.naturals 5:=by rw [d5,d6];exact rank
      have dz:d.naturals 30=0:=by simpa [d,numericalDecodeAfter,Fin.ext_iff] using hz
      have do_:d.naturals 31=1:=by simpa [d,numericalDecodeAfter,Fin.ext_iff] using h1
      have dt:d.naturals 29=2:=by simpa [d,numericalDecodeAfter,Fin.ext_iff] using h2
      have noDecode:∀i,i<5→(runFrom (levelProgram k) A tape s i).pc≠hook:=by
        intro i hi;interval_cases i
        all_goals simp [runFrom,transition,hpc,hs,hz,flag,rank,notLess,naturalOperation,Fin.ext_iff]
        all_goals (try split_ifs) <;>(try simp only [controlLabel,Fin.ext_iff]) <;>omega
      have rest:=ready_no_hook k hook hookBound A tape d horizontal identity pc hs dh dr dz do_ dt
      rw [d5,d6] at rest
      have full:=noHook_append A tape s hook 5 _ noDecode (by rw [execute];exact rest)
      simpa only [numericalContinuationSteps,if_pos flag,if_pos rank,identity] using full
    · have bad:s.naturals 5<s.naturals 196:=by omega
      simp only [numericalContinuationSteps,if_pos flag,if_neg rank]
      intro i hi;interval_cases i
      all_goals simp [runFrom,transition,hpc,hs,hz,flag,bad,naturalOperation,Fin.ext_iff] <;>(try simp only [controlLabel,Fin.ext_iff]) <;>omega
  · simp only [numericalContinuationSteps,if_neg flag]
    intro i hi;interval_cases i
    all_goals simp [runFrom,transition,hpc,hs,hz,flag,naturalOperation,Fin.ext_iff] <;>(try simp only [controlLabel,Fin.ext_iff]) <;>omega

theorem numerical_continuation_trace_zero {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (s:MachineState actualLevelProgram)
    (_b wordBits:ℕ) (horizontal:Bool)
    (hpc:s.pc=controlLabel actualLocalSplitKernel 74 (by decide)) (hs:s.status=.running)
    (hh:s.naturals 22=if horizontal then 1 else 0)
    (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2):
    traceSum levelDescriptorCharge A tape s
        (numericalContinuationSteps (s.naturals 5) (s.naturals 196) (s.naturals 197) (s.naturals 198))=0 ∧
      traceAll (levelDescriptorFits wordBits cap) A tape s
        (numericalContinuationSteps (s.naturals 5) (s.naturals 196) (s.naturals 197) (s.naturals 198)):=by
  have avoid:=numerical_continuation_no_hook actualLocalSplitKernel 4419
    (by change 1200≤4419;decide) A tape s horizontal hpc hs hh hz h1 h2
  exact ⟨traceSum_zero_of_no_hook 4419 192 196 A tape s _ avoid,
    traceAll_fits_of_no_hook 4419 192 196 wordBits A tape s _ avoid⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM

