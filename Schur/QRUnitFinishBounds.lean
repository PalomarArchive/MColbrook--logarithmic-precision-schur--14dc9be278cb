module
public import Schur.QRUnitVectorBounds
public section
namespace SchurFormal.QRUnitVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance unitFinishBoundLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32:ℕ)≠0;decide⟩

theorem unit_normalize_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b width src dst k M:ℕ) (hb:2≤b)
    (hpc:s.pc=160) (hc:UnitContext s b width src dst k)
    (h3:s.naturals 3=width) (h4:s.naturals 4=dst)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hdst:dst+2*width+1≤M)
    (hLiteral:NativeLiteralBound unitProgram M) :
    ∃steps,steps≤25*width+20 ∧
      (runFrom unitProgram A tape s steps).pc=250 ∧
      (runFrom unitProgram A tape s steps).status=.running ∧
      (∀r,(runFrom unitProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps → ∀r,(runFrom unitProgram A tape s u).naturals r≤M^(2^32) := by
  let q:=runFrom unitProgram A tape s (11*width+6)
  have hq:=unit_normV_call unitFallback A tape s b width dst hb hpc hc.status hc.precision h3 h4
  have cq:=unit_context_call s q b width src dst k hc hq.1
  have nq:=linked_qr_norm_natural_bounds (unitNormVEmbedding unitFallback) (fun _ h=>h)
    A tape s b width dst M hb hpc hc.status hc.precision h3 h4 hM hNat hdst
  let p:=unitNormalizeStart q
  have cp:=unitNormalizeStart_context q b width src dst k cq
  have p3:p.naturals 3=width:=by simp [p,unitNormalizeStart,cq.width]
  have p4:p.naturals 4=dst:=by simp [p,unitNormalizeStart,cq.dst]
  have p5:p.naturals 5=dst:=by simp [p,unitNormalizeStart,cq.dst]
  have pNat:=unit_normalize_start_naturals q M nq.2
  obtain ⟨tail,hTail,hz,hzpc,hSourceReturn,hSourceStatus⟩:=
    unit_raw_normalize_call A tape p b width dst rfl cp.status cp.precision p3 p4 p5
  let z:=runFrom unitProgram A tape p tail
  have cz:=unit_context_call p z b width src dst k cp hz
  have nz:=linked_qr_normalize_natural_bounds (unitNormalizeEmbedding unitFallback) (fun _ h=>h)
    A tape p b width dst dst M tail rfl cp.status cp.precision p3 p4 p5 hM pNat
    (by omega) (by omega) hSourceReturn hSourceStatus
  have hStart:=unit_normalize_start_steps A tape q hq.2.1 cq.status cq.zero
  have hFinish:=unit_normalize_finish_steps A tape z hzpc cz.status cz.zero
  have he:runFrom unitProgram A tape s ((11*width+6)+(5+(tail+2)))=unitNormalizeFinish z:=by
    rw [runFrom_add,runFrom_add,hStart,runFrom_add,hFinish]
  refine ⟨(11*width+6)+(5+(tail+2)),by omega,?_,?_,?_,?_⟩
  · rw [he];rfl
  · rw [he];exact cz.status
  · rw [he];exact unit_normalize_finish_naturals z M nz.2
  · have last:=prefix_naturals_append A tape p z tail 2 (M^(2^32)) rfl
      (fun u hu r=>(nz.1 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (unit_control_prefix_naturals A tape z M 2 (by decide) hM hLiteral nz.2)
    have mid:=prefix_naturals_append A tape q p 5 (tail+2) (M^(2^32)) hStart
      (unit_control_prefix_naturals A tape q M 5 (by decide) hM hLiteral nq.2) last
    exact prefix_naturals_append A tape s q (11*width+6) (5+(tail+2)) (M^(2^32)) rfl
      (fun u hu r=>(nq.1 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide))) mid

end SchurFormal.QRUnitVM
