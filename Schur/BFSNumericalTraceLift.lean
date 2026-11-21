module
public import Schur.BFSDescriptorTrace
public import Schur.BFSLevelNumericalCall
public section
namespace SchurFormal.BFSLevelVM
open Operational LocalSplitVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem actual_numerical_trace_lift {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (steps wordBits : ℕ)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 1200 (by decide))
    (returnPC : (runFrom splitProgram A tape
      (projectState (numericalEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s) steps).pc=5999)
    (returnStatus : (runFrom splitProgram A tape
      (projectState (numericalEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s) steps).status=.running)
    (fit : traceAll (descriptorFits 3219 128 132 wordBits cap) A tape
      (projectState (numericalEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s) steps) :
    traceSum levelDescriptorCharge A tape s (steps+1)=
      traceSum (descriptorCharge 3219 128 132) A tape
        (projectState (numericalEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s) steps ∧
    traceAll (levelDescriptorFits wordBits cap) A tape s (steps+1) := by
  let e:=numericalEmbedding actualLocalSplitKernel
  let src:=projectState e.toRegisterEmbedding 0 s
  have relation:=projectState_relation e.toRegisterEmbedding 0 s hpc
  have avoids:=runFrom_prefix_avoids_halt A tape src steps returnStatus 5999 0 split_program_return
  have active:∀i,i<steps→(runFrom splitProgram A tape src i).status=.running→e.active (runFrom splitProgram A tape src i).pc:=by
    intro i hi _
    exact avoids i hi
  have sourceRelation (i : ℕ) (hi:i≤steps) :
      StateRelation e.toRegisterEmbedding (runFrom splitProgram A tape src i) (runFrom actualLevelProgram A tape s i):=
    runFrom_subroutine e A tape src s relation i (fun j hj _=>avoids j (by omega))
  have midPC:(runFrom actualLevelProgram A tape s steps).pc=e.labels 5999:=
    (sourceRelation steps le_rfl).1.trans (congrArg e.labels returnPC)
  have noHook:(runFrom actualLevelProgram A tape s steps).pc≠(4419:Fin (actualLevelProgram.extraLabels+1)):=by
    rw [midPC]
    intro equal
    have value:=congrArg Fin.val equal
    change (7199:ℕ)=4419 at value
    omega
  have lastZero:traceSum levelDescriptorCharge A tape (runFrom actualLevelProgram A tape s steps) 1=0:=by
    apply traceSum_zero_of_no_hook 4419 192 196 A tape _ 1
    intro i hi
    have zero:i=0:=by omega
    subst i
    exact noHook
  constructor
  · rw [traceSum_add,lastZero,Nat.add_zero]
    exact traceSum_subroutine e A tape src s relation 3219 128 132 steps active
  · intro i hi
    apply (descriptorFits_relation e.toRegisterEmbedding 3219 128 132 wordBits cap _ _
      (sourceRelation i (by omega))).mpr
    by_cases earlier:i<steps
    · exact fit i earlier
    · have equal:i=steps:=by omega
      subst i
      intro _ impossible
      have conflict:=returnPC.symm.trans impossible
      have value:=congrArg Fin.val conflict
      change (5999:ℕ)=3219 at value
      omega

#print axioms actual_numerical_trace_lift
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
