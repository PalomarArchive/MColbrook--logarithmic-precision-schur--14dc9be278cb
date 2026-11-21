module
public import Schur.QRUnitPrefixBounds
public section
namespace SchurFormal.QRUnitVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance unitVectorBoundLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32:ℕ)≠0;decide⟩

theorem unit_copy_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b width src dst k M:ℕ)
    (hpc:s.pc=70) (hc:UnitContext s b width src dst k)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsrc:src+2*width+1≤M) (hdst:dst+2*width+1≤M)
    (hLiteral:NativeLiteralBound unitProgram M) :
    let t:=runFrom unitProgram A tape s (25*width+13)
    UnitContext t b width src dst k ∧ t.pc=120 ∧
      (∀r,t.naturals r≤M) ∧
      ∀u,u≤25*width+13 → ∀r,(runFrom unitProgram A tape s u).naturals r≤M^(2^32) := by
  let p:=unitCopyStart s
  have cp:=unitCopyStart_context s b width src dst k hc
  have p3:p.naturals 3=width:=by simp [p,unitCopyStart,hc.width]
  have p4:p.naturals 4=src:=by simp [p,unitCopyStart,hc.src]
  have p5:p.naturals 5=2:=by simp [p,unitCopyStart]
  have p6:p.naturals 6=src:=by simp [p,unitCopyStart,hc.src]
  have p7:p.naturals 7=2:=by simp [p,unitCopyStart]
  have p8:p.naturals 8=dst:=by simp [p,unitCopyStart,hc.dst]
  have p9:p.naturals 9=2:=by simp [p,unitCopyStart]
  let q:=runFrom unitProgram A tape p (25*width+4)
  have hq:=unit_raw_copy_call A tape p b width src dst rfl cp.status cp.precision
    p3 p4 p5 p6 p7 p8 p9
  have cq:=unit_context_call p q b width src dst k cp hq.1
  have pNat:=unit_copy_start_naturals s M hM hNat
  have nq:=linked_qr_axpy_natural_bounds (unitCopyEmbedding unitFallback) (fun _ h=>h)
    A tape p b width src 2 src 2 dst 2 M rfl cp.status cp.precision
      p3 p4 p5 p6 p7 p8 p9 hM pNat (by omega) (by omega) (by omega)
  have hStart:=unit_copy_start_steps A tape s hpc hc.status hc.zero hc.two
  have he:runFrom unitProgram A tape s (25*width+13)=q:=by
    rw [show 25*width+13=9+(25*width+4) by omega,runFrom_add,hStart]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he];exact cq
  · rw [he];exact hq.2
  · rw [he];exact nq.2
  · rw [show 25*width+13=9+(25*width+4) by omega]
    exact prefix_naturals_append A tape s p 9 (25*width+4) (M^(2^32)) hStart
      (unit_control_prefix_naturals A tape s M 9 (by decide) hM hLiteral hNat)
      (fun t ht r=>(nq.1 t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide)))

theorem unit_vector_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b width src dst k M:ℕ)
    (hpc:s.pc=120) (hc:UnitContext s b width src dst k)
    (hk:k<width) (hn:realValue (s.reals 16)≠0)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hdst:dst+2*width+1≤M)
    (hLiteral:NativeLiteralBound unitProgram M) :
    let t:=runFrom unitProgram A tape s 19
    UnitContext t b width src dst k ∧ t.pc=160 ∧ t.naturals 3=width ∧ t.naturals 4=dst ∧
      (∀r,t.naturals r≤M) ∧
      ∀u,u≤19 → ∀r,(runFrom unitProgram A tape s u).naturals r≤M^(2^32) := by
  let a:MachineState unitProgram:={s with pc:=122}
  have ca:=unit_context_pc s b width src dst k hc 122
  let p:=unitLeadingStart a
  have cp:=unitLeadingStart_context a b width src dst k ca
  let q:=runFrom unitProgram A tape p 4
  have hq:=unit_raw_leading_call A tape p b rfl cp.status cp.precision
  have cq:=unit_context_call p q b width src dst k cp hq.1
  have he:runFrom unitProgram A tape s 19=unitStoreLeading q:=by
    rw [show 19=2+(5+(4+8)) by decide,runFrom_add,
      unit_copy_nonzero_finish A tape s hpc hc.status hc.realZero hn,
      runFrom_add,unit_leading_start_steps A tape a rfl ca.status,runFrom_add]
    exact unit_store_leading_steps A tape q hq.2 cq.status cq.zero cq.one cq.two
  have hsource:=QRLeadingVM.leading_entry_steps A tape
    (projectState (unitLeadingEmbedding unitFallback).toRegisterEmbedding 0 p)
    b rfl cp.status cp.precision
  have hsourceStatus:
      (runFrom QRLeadingVM.leadingProgram A tape
        (projectState (unitLeadingEmbedding unitFallback).toRegisterEmbedding 0 p) 4).status=.running:=by
    rw [hsource];exact cp.status
  have nq:=linked_qr_leading_natural_bounds (unitLeadingEmbedding unitFallback) (fun _ h=>h)
    A tape p 4 M rfl hsourceStatus hNat
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [he];exact unitStoreLeading_context q b width src dst k cq
  · rw [he];rfl
  · rw [he];simp [unitStoreLeading,cq.width]
  · rw [he];simp [unitStoreLeading,cq.dst]
  · rw [he];exact unit_store_leading_naturals q b width src dst k M cq hk nq.2 hdst
  · exact unit_control_prefix_naturals A tape s M 19 (by decide) hM hLiteral hNat

end SchurFormal.QRUnitVM
