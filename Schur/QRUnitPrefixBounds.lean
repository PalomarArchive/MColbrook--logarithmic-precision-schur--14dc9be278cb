module
public import Schur.QRUnitCallBounds
public section
namespace SchurFormal.QRUnitVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance unitPrefixBoundLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32:ℕ)≠0;decide⟩

theorem unit_initial_norm_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ) (k:Fin width) (M:ℕ)
    (hb:2≤b) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 16=width) (hsrc:s.naturals 17=src)
    (hdst:s.naturals 18=dst) (hk:s.naturals 19=k.val)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:src+2*width+1≤M)
    (hLiteral:NativeLiteralBound unitProgram M) :
    (∀r,(runFrom unitProgram A tape s (11*width+20)).naturals r≤M) ∧
    ∀t,t≤11*width+20 → ∀r,(runFrom unitProgram A tape s t).naturals r≤M^(2^32) := by
  let p:=unitInitialize s b
  have cp:=unit_initialize_context s b width src dst k.val hs hp hw hsrc hdst hk
  have p3:p.naturals 3=width:=by simp [p,unitInitialize,hw]
  have p4:p.naturals 4=src:=by simp [p,unitInitialize,hsrc]
  let q:=runFrom unitProgram A tape p (11*width+6)
  have hq:=unit_normX_call unitFallback A tape p b width src hb rfl cp.status cp.precision p3 p4
  have cq:=unit_context_call p q b width src dst k.val cp hq.1
  have pNat:=unit_initialize_naturals s b M hM hNat
  have nq:=linked_qr_norm_natural_bounds (unitNormXEmbedding unitFallback) (fun _ h=>h)
    A tape p b width src M hb rfl cp.status cp.precision p3 p4 hM pNat hend
  have hInit:=unit_initialize_steps A tape s b hpc hs hp
  have hMid:=unit_norm_middle_steps A tape q hq.2.1 cq.status cq.one cq.two
  have he:runFrom unitProgram A tape s (11*width+20)=unitNormMiddle q:=by
    rw [show 11*width+20=7+((11*width+6)+7) by omega,runFrom_add,hInit,runFrom_add]
    exact hMid
  constructor
  · rw [he]
    exact unit_norm_middle_naturals q b width src dst k.val M cq k.isLt nq.2 hend
  · have hTail:=prefix_naturals_append A tape p q (11*width+6) 7 (M^(2^32)) rfl
      (fun t ht r=>(nq.1 t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (unit_control_prefix_naturals A tape q M 7 (by decide) hM hLiteral nq.2)
    rw [show 11*width+20=7+((11*width+6)+7) by omega]
    exact prefix_naturals_append A tape s p 7 ((11*width+6)+7) (M^(2^32)) hInit
      (unit_control_prefix_naturals A tape s M 7 (by decide) hM hLiteral hNat) hTail

theorem unit_phase_route_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b width src dst k M:ℕ) (hb:2≤b)
    (hpc:s.pc=43) (hc:UnitContext s b width src dst k)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hLiteral:NativeLiteralBound unitProgram M) :
    ∃steps,steps≤15 ∧
      UnitContext (runFrom unitProgram A tape s steps) b width src dst k ∧
      (runFrom unitProgram A tape s steps).pc=70 ∧
      (∀r,(runFrom unitProgram A tape s steps).naturals r≤M) ∧
      ∀t,t≤steps → ∀r,(runFrom unitProgram A tape s t).naturals r≤M^(2^32) := by
  by_cases hn:realValue (s.reals 16)=0
  · have he:=unit_phase_zero_skip A tape s hpc hc.status hc.realZero hn
    refine ⟨1,by decide,?_,?_,?_,?_⟩
    · rw [he];exact unit_context_pc s b width src dst k hc 70
    · rw [he]
    · rw [he];exact hNat
    · exact unit_control_prefix_naturals A tape s M 1 (by decide) hM hLiteral hNat
  · let p:=unitPhaseStart s
    have cp:=unitPhaseStart_context s b width src dst k hc
    let q:=runFrom unitProgram A tape p 9
    have hq:=unit_phase_call unitFallback A tape p b hb rfl cp.status cp.precision
    have cq:=unit_context_call p q b width src dst k cp hq.1
    have hsource:=QRPhaseVM.phase_entry_return A tape
      (projectState (unitPhaseEmbedding unitFallback).toRegisterEmbedding 0 p)
      b hb rfl cp.status cp.precision
    have qBounds:=linked_qr_phase_natural_bounds (unitPhaseEmbedding unitFallback)
      (fun _ h=>h) A tape p 9 M rfl hsource.2.1 hNat
    have he:runFrom unitProgram A tape s 15=unitPhaseFinish q:=by
      rw [show 15=3+(9+3) by decide,runFrom_add,
        unit_phase_start_steps A tape s hpc hc.status hc.realZero hn,runFrom_add]
      exact unit_phase_finish_steps A tape q hq.2.1 cq.status
    refine ⟨15,le_rfl,?_,?_,?_,?_⟩
    · rw [he];exact unitPhaseFinish_context q b width src dst k cq
    · rw [he];rfl
    · rw [he];exact qBounds.2
    · exact unit_control_prefix_naturals A tape s M 15 (by decide) hM hLiteral hNat

end SchurFormal.QRUnitVM
