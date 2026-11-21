module
public import Schur.QRFactorInitializationBounds
public import Schur.QRFactorReflectorBounds
public section
namespace SchurFormal.QRFactorVM
open Operational NativeControl.Compiler QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem factor_entry_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (b width input rbase ubase scratch M:ℕ)
    (hb:2≤b) (hm0:1≤width)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 48=width) (hinput:s.naturals 49=input)
    (hr:s.naturals 50=rbase) (hu:s.naturals 51=ubase) (hw:s.naturals 52=scratch)
    (hi:StorageInvariant s) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hLiteral:NativeLiteralBound factorProgram M)
    (hUnitLiteral:NativeLiteralBound QRUnitVM.unitProgram M)
    (hMaskLiteral:NativeLiteralBound QRTriMaskVM.triMaskProgram M) :
    ∃steps,steps≤4096*(width+1)^3 ∧
      (runFrom factorProgram A tape s steps).pc=1500 ∧
      (runFrom factorProgram A tape s steps).status=.running ∧
      (∀r,(runFrom factorProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps → ∀r,(runFrom factorProgram A tape s u).naturals r≤M^(2^64) := by
  have hScratch:scratch+4*width≤M:=by
    unfold applyWorkspaceEnd applyOutBase applyRightBase factorApplyWork at hend
    omega
  have hScratchM:scratch≤M:=by omega
  have hStride:2*(width+1)≤M:=by omega
  have hU:ubase+2*(width+1)*width≤M:=by nlinarith
  let it:=28*width^2+9*width+42
  let p:=runFrom factorProgram A tape s it
  have hInit:=factor_initialization A tape s b width input rbase ubase scratch hb hir hru
    hpc hs hp hm hinput hr hu hw hi
  have nInit:=factor_initialization_natural_bounds A tape s b width input rbase ubase scratch M hb hir hru
    hpc hs hp hm hinput hr hu hw hi hM hNat hScratch hU hStride hLiteral
  have ready:FactorNativeReady p b width input rbase ubase scratch 0:=
    ⟨hInit.context,hInit.storage,hInit.pc,hInit.leading⟩
  obtain ⟨loop,hLoop,rLoop,nLoop,pLoop⟩:=factor_iterations_natural_bounds A tape p b width input rbase ubase scratch
    0 width M hb hm0 hru hus hsmall (by omega) ready hM nInit.1 hend hLiteral hUnitLiteral hMaskLiteral
  let q:=runFrom factorProgram A tape p loop
  have rq:FactorNativeReady q b width input rbase ubase scratch width:=by
    simpa only [Nat.zero_add] using rLoop
  have hReturn:=factor_return_steps A tape q width rq.pc rq.context.status rq.context.order rq.leading
  have he:runFrom factorProgram A tape s (it+(loop+1))={q with pc:=1500}:=by
    rw [runFrom_add,runFrom_add,hReturn]
  refine ⟨it+(loop+1),?_,?_,?_,?_,?_⟩
  · dsimp [it];nlinarith
  · rw [he]
  · rw [he];exact rq.context.status
  · rw [he];exact nLoop
  · exact prefix_naturals_append A tape s p it (loop+1) (M^(2^64)) rfl nInit.2
      (prefix_naturals_append A tape p q loop 1 (M^(2^64)) rfl pLoop
        (factor_control_prefix_naturals A tape q M 1 (by decide) hM hLiteral nLoop))

theorem factor_all_naturals_bound {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (b width input rbase ubase scratch M:ℕ)
    (hb:2≤b) (hm0:1≤width)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 48=width) (hinput:s.naturals 49=input)
    (hr:s.naturals 50=rbase) (hu:s.naturals 51=ubase) (hw:s.naturals 52=scratch)
    (hi:StorageInvariant s) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hLiteral:NativeLiteralBound factorProgram M)
    (hUnitLiteral:NativeLiteralBound QRUnitVM.unitProgram M)
    (hMaskLiteral:NativeLiteralBound QRTriMaskVM.triMaskProgram M) :
    ∀t,∀r,(runFrom factorProgram A tape s t).naturals r≤M^(2^64) := by
  obtain ⟨steps,hSteps,hrtn,hsr,hEnd,hPrefix⟩:=factor_entry_natural_bounds A tape s b width input rbase ubase scratch M
    hb hm0 hir hru hus hsmall hpc hs hp hm hinput hr hu hw hi hM hNat hend hLiteral hUnitLiteral hMaskLiteral
  intro t r
  by_cases ht:t≤steps
  · exact hPrefix t ht r
  · have hc:factorProgram.code (runFrom factorProgram A tape s steps).pc=.halt 0:=by
      rw [hrtn];exact factor_code_1500
    rw [show t=steps+(t-steps) by omega,runFrom_add,runFrom_halt_naturals A tape _ 0 hc]
    exact (hEnd r).trans (Nat.le_self_pow (by decide) M)

end SchurFormal.QRFactorVM
