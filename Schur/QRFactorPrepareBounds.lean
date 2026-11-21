module
public import Schur.QRFactorSetupBounds
public section
namespace SchurFormal.QRFactorVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem factor_prepare_unit_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (b width input rbase ubase scratch:ℕ) (k:Fin width) (M:ℕ)
    (hc:FactorContext s b width input rbase ubase scratch) (hi:StorageInvariant s)
    (hpc:s.pc=190) (hk:s.naturals 53=k.val)
    (hr:rbase+2*width*width≤scratch) (hu:ubase+2*width*width≤scratch)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:scratch+2*width≤M)
    (hLiteral:NativeLiteralBound factorProgram M) :
    (∀r,(runFrom factorProgram A tape s (24*width+8*k.val+28)).naturals r≤M) ∧
      ∀u,u≤24*width+8*k.val+28 → ∀r,(runFrom factorProgram A tape s u).naturals r≤M^(2^64) := by
  let p:=factorColumnStart s
  have cp:=factorColumnStart_context s b width input rbase ubase scratch hc
  let c:=factorColumnConfig width rbase scratch k.val
  have pi:CopyVM.Inputs (projectState (factorColumnCopyEmbedding factorFallback).toRegisterEmbedding 0 p) c:=by
    constructor
    · exact cp.status
    · change p.naturals 3=width;simp [p,factorColumnStart,hc.order]
    · change p.naturals 4=1;simp [p,factorColumnStart]
    · change p.naturals 5=rbase;simp [p,factorColumnStart,hc.rBase]
    · change p.naturals 6=scratch;simp [p,factorColumnStart,hc.xBase]
    · change p.naturals 7=width;simp [p,factorColumnStart,hc.order]
    · change p.naturals 8=1;simp [p,factorColumnStart]
    · change p.naturals 9=0;simp [p,factorColumnStart]
    · change p.naturals 10=k.val;simp [p,factorColumnStart,hk]
    · change p.naturals 11=0;simp [p,factorColumnStart]
    · change p.naturals 12=0;simp [p,factorColumnStart]
  have sep:CopyVM.Separated c:=by
    apply CopyVM.separated_of_disjoint_intervals c (by dsimp [c,factorColumnConfig];omega)
      (by simp [c,factorColumnConfig])
    left;simpa [c,factorColumnConfig] using hr
  let q:=runFrom factorProgram A tape p (24*width+5)
  have hq:=factor_copy_call (factorColumnCopyEmbedding factorFallback)
    (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
    A tape p c rfl pi sep (by simp [c,factorColumnConfig])
  have qframe:FactorCallFrame p q:=hq.1
  have cq:=factor_context_call p q b width input rbase ubase scratch cp qframe
  have qk:q.naturals 53=k.val:=by
    rw [qframe.naturals 53 (by decide)];simpa [p,factorColumnStart] using hk
  have np:=factor_column_start_naturals s M hM hNat
  have nq:=linked_copy_natural_bounds (factorColumnCopyEmbedding factorFallback) (fun _ h=>h)
    A tape p c M rfl pi hM np (by simp [c,factorColumnConfig])
    (by simpa [c,factorColumnConfig] using hend)
  let r:=factorTailStart q b
  have cr:=factorTailStart_context q b width input rbase ubase scratch cq
  have r3:r.naturals 3=2*k.val:=by simp [r,factorTailStart,qk,Nat.mul_comm]
  have r4:r.naturals 4=scratch:=by simp [r,factorTailStart,cq.xBase]
  have nr:=factor_tail_start_naturals q b k.val M qk nq.2 (by have hlt:=k.isLt;omega)
  let z:=runFrom factorProgram A tape r (4*(2*k.val)+3)
  have hz:=factor_fill_call (factorTailZeroEmbedding factorFallback)
    (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
    A tape r (2*k.val) scratch rfl cr.status r3 r4
  have cz:=factor_context_call r z b width input rbase ubase scratch cr hz.1
  have nz:=linked_fill_natural_bounds (factorTailZeroEmbedding factorFallback) (fun _ h=>h)
    A tape r (2*k.val) scratch M rfl cr.status r3 r4 hM nr (by have hlt:=k.isLt;omega)
  have hStart:=factor_column_start_steps A tape s width k.val hpc hc.status hc.order hk k.isLt hc.zero hc.one
  have hTail:=factor_tail_start_steps A tape q b hq.2.1 cq.status cq.precision cq.zero cq.two
  have hUnit:=factor_unit_start_steps A tape z hz.2.1 cz.status cz.zero
  have cost:24*width+8*k.val+28=11+((24*width+5)+(4+((4*(2*k.val)+3)+5))):=by omega
  have he:runFrom factorProgram A tape s (24*width+8*k.val+28)=factorUnitStart z:=by
    rw [cost,runFrom_add,hStart,runFrom_add,runFrom_add,hTail,runFrom_add,hUnit]
  constructor
  · rw [he];exact factor_unit_start_naturals z M nz.2
  · have last:=prefix_naturals_append A tape r z (4*(2*k.val)+3) 5 (M^(2^64)) rfl
      (fun t ht i=>(nz.1 t ht i).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (factor_control_prefix_naturals A tape z M 5 (by decide) hM hLiteral nz.2)
    have a:=prefix_naturals_append A tape q r 4 ((4*(2*k.val)+3)+5) (M^(2^64)) hTail
      (factor_control_prefix_naturals A tape q M 4 (by decide) hM hLiteral nq.2) last
    have a2:=prefix_naturals_append A tape p q (24*width+5) (4+((4*(2*k.val)+3)+5)) (M^(2^64)) rfl
      (fun t ht i=>(nq.1 t ht i).trans (Nat.pow_le_pow_right (by omega) (by decide))) a
    rw [cost]
    exact prefix_naturals_append A tape s p 11 ((24*width+5)+(4+((4*(2*k.val)+3)+5))) (M^(2^64)) hStart
      (factor_control_prefix_naturals A tape s M 11 (by decide) hM hLiteral hNat) a2

end SchurFormal.QRFactorVM
