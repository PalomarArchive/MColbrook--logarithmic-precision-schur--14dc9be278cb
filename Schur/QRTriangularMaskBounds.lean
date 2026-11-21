module
public import Schur.QRTriangularMaskKernel
public import Schur.StructuralCallBounds
public import Schur.StructuralLoopCallBounds
public section
namespace SchurFormal.QRTriMaskVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance triMaskBoundsLinked_reals :
    NeZero (linkedProgram triMaskShape triMaskConstants triMaskFallback triMaskBlocks).realRegisters :=
  ⟨by change (8:ℕ)≠0;decide⟩

theorem triMask_initialize_naturals (s:MachineState triMaskProgram) (b width t M:ℕ)
    (hw:s.naturals 16=width) (ht:s.naturals 19=t)
    (hNat:∀r,s.naturals r≤M) (hW:width+1≤M) (hT:t+1≤M) :
    ∀r,(triMaskInitialize s b).naturals r≤M := by
  intro r
  simp only [triMaskInitialize,Function.update_apply,hw,ht]
  split_ifs <;> first | omega | exact hNat _

theorem triMask_one_start_naturals (s:MachineState triMaskProgram) (b M:ℕ)
    (hNat:∀r,s.naturals r≤M) : ∀r,(triMaskOneStart s b).naturals r≤M := by
  intro r
  simp only [triMaskOneStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem triMask_core_start_naturals (s:MachineState triMaskProgram) (M:ℕ)
    (hNat:∀r,s.naturals r≤M) : ∀r,(triMaskCoreStart s).naturals r≤M := by
  intro r
  simp only [triMaskCoreStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem triMask_control_prefix_naturals {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState triMaskProgram) (M steps:ℕ) (hsteps:steps≤16)
    (hM:2≤M) (hLiteral:NativeLiteralBound triMaskProgram M) (hNat:∀r,s.naturals r≤M) :
    ∀u,u≤steps → ∀r,(runFrom triMaskProgram A tape s u).naturals r≤M^(2^16) := by
  intro u hu r
  exact runFrom_prefix_naturals_bound A tape s M 16 hM hLiteral hNat u (by omega) r

theorem triMask_prepare_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState triMaskProgram) (b width base marker t M:ℕ)
    (ht:t≤width) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 16=width) (hbase:s.naturals 17=base)
    (hmarker:s.naturals 18=marker) (hprefix:s.naturals 19=t)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:marker+width+1≤M)
    (hLiteral:NativeLiteralBound triMaskProgram M) :
    (∀r,(runFrom triMaskProgram A tape s (4*width+4*t+29)).naturals r≤M) ∧
      ∀u,u≤4*width+4*t+29 → ∀r,(runFrom triMaskProgram A tape s u).naturals r≤M^(2^16) := by
  let p:=triMaskInitialize s b
  have cp:=triMask_initialize_context s b width base marker t hs hp hw hbase hmarker hprefix
  have p3:p.naturals 3=width+1:=by simp [p,triMaskInitialize,hw]
  have p4:p.naturals 4=marker:=by simp [p,triMaskInitialize,hmarker]
  let q:=runFrom triMaskProgram A tape p (4*(width+1)+3)
  have hq:=triMask_fill_call triMaskFallback (triMaskZeroEmbedding triMaskFallback)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    (fun _ h=>h) A tape p (width+1) marker rfl cp.status p3 p4
  have cq:=triMask_context_call p q b width base marker t cp hq.1
  have np:=triMask_initialize_naturals s b width t M hw hprefix hNat (by omega) (by omega)
  have nq:=linked_fill_natural_bounds (triMaskZeroEmbedding triMaskFallback) (fun _ h=>h)
    A tape p (width+1) marker M rfl cp.status p3 p4 hM np (by omega)
  let r:=triMaskOneStart q b
  have cr:=triMask_one_start_context q b width base marker t cq
  have r3:r.naturals 3=t+1:=by simp [r,triMaskOneStart,cq.prefixCount]
  have r4:r.naturals 4=marker:=by simp [r,triMaskOneStart,cq.markerBase]
  have nr:=triMask_one_start_naturals q b M nq.2
  let z:=runFrom triMaskProgram A tape r (4*(t+1)+3)
  have hz:=triMask_fill_call triMaskFallback (triMaskOneEmbedding triMaskFallback)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    (fun _ h=>h) A tape r (t+1) marker rfl cr.status r3 r4
  have cz:=triMask_context_call r z b width base marker t cr hz.1
  have nz:=linked_fill_natural_bounds (triMaskOneEmbedding triMaskFallback) (fun _ h=>h)
    A tape r (t+1) marker M rfl cr.status r3 r4 hM nr (by omega)
  let out:=triMaskCoreStart z
  have hStart:=triMask_initialize_steps A tape s b hpc hs hp
  have hOne:=triMask_one_start_steps A tape q b hq.2.1 cq.status cq.precision cq.zero
  have hCore:=triMask_core_start_steps A tape z hz.2.1 cz.status cz.zero
  have he:runFrom triMaskProgram A tape s (4*width+4*t+29)=out:=by
    rw [show 4*width+4*t+29=7+((4*(width+1)+3)+(4+((4*(t+1)+3)+4))) by omega,
      runFrom_add,hStart,runFrom_add,runFrom_add,hOne,runFrom_add,hCore]
  constructor
  · rw [he];exact triMask_core_start_naturals z M nz.2
  · have last:=prefix_naturals_append A tape r z (4*(t+1)+3) 4 (M^(2^16)) rfl
      (fun u hu i=>(nz.1 u hu i).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (triMask_control_prefix_naturals A tape z M 4 (by decide) hM hLiteral nz.2)
    have mid:=prefix_naturals_append A tape q r 4 ((4*(t+1)+3)+4) (M^(2^16)) hOne
      (triMask_control_prefix_naturals A tape q M 4 (by decide) hM hLiteral nq.2) last
    have body:=prefix_naturals_append A tape p q (4*(width+1)+3)
      (4+((4*(t+1)+3)+4)) (M^(2^16)) rfl
      (fun u hu i=>(nq.1 u hu i).trans (Nat.pow_le_pow_right (by omega) (by decide))) mid
    rw [show 4*width+4*t+29=7+((4*(width+1)+3)+(4+((4*(t+1)+3)+4))) by omega]
    exact prefix_naturals_append A tape s p 7 ((4*(width+1)+3)+(4+((4*(t+1)+3)+4)))
      (M^(2^16)) hStart (triMask_control_prefix_naturals A tape s M 7 (by decide) hM hLiteral hNat) body

theorem triMask_entry_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState triMaskProgram) (b width base marker t M:ℕ)
    (hb:2≤b) (ht:t≤width) (hsep:base+2*width*width≤marker)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 16=width) (hbase:s.naturals 17=base)
    (hmarker:s.naturals 18=marker) (hprefix:s.naturals 19=t)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:marker+width+1≤M) (hLiteral:NativeLiteralBound triMaskProgram M) :
    (∀r,(runFrom triMaskProgram A tape s (10*width^2+12*width+4*t+38)).naturals r≤M) ∧
      ∀u,u≤10*width^2+12*width+4*t+38 → ∀r,
        (runFrom triMaskProgram A tape s u).naturals r≤M^(2^16) := by
  let p:=runFrom triMaskProgram A tape s (4*width+4*t+29)
  have h:=triMask_prepare A tape s b width base marker t hb ht hsep hpc hs hp hw hbase hmarker hprefix
  have np:=triMask_prepare_natural_bounds A tape s b width base marker t M ht hpc hs hp
    hw hbase hmarker hprefix hM hNat hend hLiteral
  let q:=runFrom triMaskProgram A tape p ((10*width+8)*width+7)
  have hq:=triMask_core_call triMaskFallback A tape p b width base marker t
    (fun u v:Fin width=>MultiplyVM.memoryComplex s.memory base width u.val v.val)
    h.pc h.context.status h.context.precision h.input0 h.input3 h.input4
    (Or.inr hsep) h.markers h.matrix
  have cq:=triMask_context_call p q b width base marker t h.context hq.1
  have nq:=linked_mask_natural_bounds (triMaskCoreEmbedding triMaskFallback) (fun _ h=>h)
    A tape p b width base marker M h.pc h.context.status h.context.precision h.input0 h.input3 h.input4
      hM np.1 (by omega) (by omega)
  have hFinish:=triMask_finish_steps A tape q hq.2.1 cq.status
  have hcost:10*width^2+12*width+4*t+38=(4*width+4*t+29)+(((10*width+8)*width+7)+2):=by ring
  have he:runFrom triMaskProgram A tape s (10*width^2+12*width+4*t+38)=triMaskFinish q:=by
    rw [hcost,runFrom_add,runFrom_add,hFinish]
  constructor
  · rw [he];exact nq.2
  · rw [hcost]
    exact prefix_naturals_append A tape s p (4*width+4*t+29) (((10*width+8)*width+7)+2)
      (M^(2^16)) rfl np.2
      (prefix_naturals_append A tape p q ((10*width+8)*width+7) 2 (M^(2^16)) rfl
        (fun u hu r=>(nq.1 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide)))
        (triMask_control_prefix_naturals A tape q M 2 (by decide) hM hLiteral nq.2))

end SchurFormal.QRTriMaskVM
