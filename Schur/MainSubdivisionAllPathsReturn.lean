module
public import Schur.MainFinalOutputRun
public section
namespace SchurFormal.MainVM
open Operational QRFactorVM ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- Metadata at the literal Main return, on both normal and exceptional paths. -/
structure MainSubdivisionAllPathsReturn (out:MachineState mainProgram) (n kd kp:ℕ):Prop where
  context:MainScheduleContext out n kd kp
  pc:out.pc=mainPC 850
  exceptional:I0Memory n (requestedPrecision n kd kp) out.memory
  output:out.naturals (heapBaseRegister 16)=BFSHeap.base n .output
  normal:out.naturals (mainN 23)=0 →
    UpperTriangular (factorMemoryMatrix n out.memory (out.naturals (mainN 9))) ∧
    out.naturals (mainN 54)+2*n*n≤BFSHeap.base n .output ∧
    out.naturals (mainN 9)+2*n*n≤BFSHeap.base n .output

theorem main_finish_all_paths {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp:ℕ) (hv:Valid n kd kp)
    (ret:MainSubdivisionAllPathsReturn s n kd kp)
    (native:∀r,s.naturals r≤mainNativeEnvelope n kd kp):
    ∃steps≤48*n^2+50,∃base,
      let out:=runFrom mainProgram A tape s steps
      out.status=.halted base ∧ out.precision=some (requestedPrecision n kd kp) ∧
      UpperTriangular (representedOutput (n:=n) out).2 ∧
      (∀r,out.naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀t,t≤steps → ∀r,(runFrom mainProgram A tape s t).naturals r≤mainNativeEnvelope n kd kp^(2^48):=by
  by_cases normal:s.naturals (mainN 23)=0
  · obtain ⟨tri,qroom,troom⟩:=ret.normal normal
    obtain ⟨halt,precision,_,pair,last,through⟩:=main_final_normal_run A tape s kd kp
      (s.naturals (mainN 54)) (s.naturals (mainN 9)) hv ret.pc ret.context normal rfl rfl
      ret.output qroom troom native
    exact ⟨48*n^2+46,by omega,BFSHeap.base n .output,halt,precision,by rw [pair];exact tri,last,through⟩
  · obtain ⟨halt,precision,pair,last,through⟩:=main_final_exception_run A tape s kd kp hv
      ret.pc ret.context normal ret.exceptional native
    refine ⟨2,by omega,0,halt,precision,?_,last,through⟩
    rw [pair]
    intro i j _
    rfl

end SchurFormal.MainVM
