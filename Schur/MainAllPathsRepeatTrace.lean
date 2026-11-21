module
public import Schur.MainAllPathsRepeatTraceStep
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue BFSPhysical NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem main_all_paths_repeat_trace {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (n D gridBits M : ℕ) (numeric : SweepNumerics p n)
    (resources : ∀j,SweepNaturalResources p (mainRepeatData n p.magnitude j) M)
    (snapshot : ∀j,(mainRepeatData n p.magnitude j).snapshot+2*(n+1)≤M)
    (room : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (literal : NativeLiteralBound actualSubdivisionProgram M)
    (traceAtReturn : ∀j nodes s,MainAllPathsRepeatState p n D gridBits M j nodes s →
      ∀T,
        (runFrom actualLevelProgram A tape (repeatPreparedProjection s) T).pc=
          controlLabel actualLocalSplitKernel 1199 (by decide) →
        (runFrom actualLevelProgram A tape (repeatPreparedProjection s) T).status=.running →
        LevelTraceLedger A tape (repeatPreparedProjection s) p T)
    (s : MachineState actualSubdivisionProgram)
    (pc:s.pc=repeatLabel actualLocalSplitKernel 0 (by decide)) (status:s.status=.running)
    (ready:MainAllPathsRepeatReady p n D gridBits M (initializeAfter actualLocalSplitKernel s))
    (steps:ℕ)
    (endPC:(runFrom actualSubdivisionProgram A tape s steps).pc=repeatLabel actualLocalSplitKernel 19 (by decide))
    (endStatus:(runFrom actualSubdivisionProgram A tape s steps).status=.running):
    traceAll (descriptorFits 4439 192 196 (2*p.wordWidth) cap) A tape s steps ∧
      traceSum (descriptorCharge 4439 192 196) A tape s steps≤p.entryCap-s.naturals 7 := by
  let Ready:=MainAllPathsRepeatReady p n D gridBits M
  have bound:∀q,Ready q → q.naturals 7≤p.entryCap:=by
    intro q hq
    obtain ⟨j,nodes,h⟩:=hq
    exact h.entries
  have level:∀q,Ready q → q.naturals 8≠q.naturals 0 → q.naturals 58<D →
      ∃T,
        let out:=runFrom actualSubdivisionProgram A tape q T
        RepeatLevelControl actualLocalSplitKernel q out ∧
        (out.naturals 23=0 → Ready (continueAfter actualLocalSplitKernel out)) ∧
        traceAll (descriptorFits 4439 192 196 (2*p.wordWidth) cap) A tape q T ∧
        traceSum (descriptorCharge 4439 192 196) A tape q T≤p.entryCap-q.naturals 7 ∧
        (out.naturals 23=0 → q.naturals 7≤out.naturals 7 ∧
          traceSum (descriptorCharge 4439 192 196) A tape q T≤out.naturals 7-q.naturals 7):=by
    intro q hq notScalar below
    obtain ⟨T,_,call,next,_,_,_,fits,charge,normal⟩:=main_all_paths_repeat_trace_step A tape p n D gridBits M
      numeric resources snapshot room literal traceAtReturn q hq notScalar below
    exact ⟨T,call,next,fits,charge,normal⟩
  exact repeat_trace_at_entry_return actualLocalSplitKernel A tape 4439 192 196 (2*p.wordWidth)
    D p.entryCap (by decide) Ready (main_all_paths_repeat_control p n D gridBits M) bound level
    s pc status ready steps endPC endStatus

end SchurFormal.MainVM

