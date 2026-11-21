module
public import Schur.QRFactorSetupBounds
public section
namespace SchurFormal.QRFactorVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

theorem factor_initialization_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (b width input rbase ubase scratch M:ℕ) (hb:2≤b)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 48=width) (hinput:s.naturals 49=input)
    (hr:s.naturals 50=rbase) (hu:s.naturals 51=ubase) (hw:s.naturals 52=scratch)
    (hi:StorageInvariant s) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hScratch:scratch+4*width≤M) (hU:ubase+2*(width+1)*width≤M)
    (hStride:2*(width+1)≤M) (hLiteral:NativeLiteralBound factorProgram M) :
    (∀r,(runFrom factorProgram A tape s (28*width^2+9*width+42)).naturals r≤M) ∧
      ∀u,u≤28*width^2+9*width+42 → ∀r,(runFrom factorProgram A tape s u).naturals r≤M^(2^64) := by
  let p:=factorInitialize s
  have cp:=factor_initialize_context s b width input rbase ubase scratch hs hp hm hinput hr hu hw
  let c:=factorInputConfig width input rbase
  have ci:=factor_initialize_inputs s width input rbase hs hm hinput hr
  have sep:CopyVM.Separated c:=by
    apply CopyVM.separated_of_disjoint_intervals c (by simp [c,factorInputConfig]) (by simp [c,factorInputConfig])
    left;simpa [c,factorInputConfig] using hir
  let ct:=(20*width+4)*width+5
  let q:=runFrom factorProgram A tape p ct
  have hq:=factor_copy_call (factorInputCopyEmbedding factorFallback)
    (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
    A tape p c rfl ci sep (by simp [c,factorInputConfig])
  have cq:=factor_context_call p q b width input rbase ubase scratch cp hq.1
  have np:=factor_initialize_naturals s width scratch M hm hw hM hNat hScratch
  have nq:=linked_copy_natural_bounds (factorInputCopyEmbedding factorFallback) (fun _ h=>h)
    A tape p c M rfl ci hM np (by simp [c,factorInputConfig])
    (by dsimp [c,factorInputConfig];nlinarith)
  let r:=factorZeroStart q b
  have cr:=factorZeroStart_context q b width input rbase ubase scratch cq
  have r3:r.naturals 3=2*width*width:=by simp [r,factorZeroStart,cq.order];ring
  have r4:r.naturals 4=ubase:=by simp [r,factorZeroStart,cq.uBase]
  have nr:=factor_zero_start_naturals q b width M cq.order nq.2 (by nlinarith)
  let z:=runFrom factorProgram A tape r (4*(2*width*width)+3)
  have hz:=factor_fill_call (factorZeroIdentityEmbedding factorFallback)
    (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
    A tape r (2*width*width) ubase rfl cr.status r3 r4
  have cz:=factor_context_call r z b width input rbase ubase scratch cr hz.1
  have nz:=linked_fill_natural_bounds (factorZeroIdentityEmbedding factorFallback) (fun _ h=>h)
    A tape r (2*width*width) ubase M rfl cr.status r3 r4 hM nr (by nlinarith)
  let u:=factorIdentityStart z b
  have cu:=factorIdentityStart_context z b width input rbase ubase scratch cz
  have u3:u.naturals 3=width:=by simp [u,factorIdentityStart,cz.order]
  have u4:u.naturals 4=ubase:=by simp [u,factorIdentityStart,cz.uBase]
  have u5:u.naturals 5=2*(width+1):=by simp [u,factorIdentityStart,cz.order,Nat.mul_comm]
  have nu:=factor_identity_start_naturals z b width M cz.order nz.2 hStride
  let v:=runFrom factorProgram A tape u (5*width+3)
  have hv:=factor_identity_call A tape u width ubase rfl cu.status u3 u4 u5
  have cv:=factor_context_call u v b width input rbase ubase scratch cu hv.1
  have nv:=linked_strided_fill_natural_bounds (factorIdentityDiagonalEmbedding factorFallback)
    (fun _ h=>h) A tape u width ubase (2*(width+1)) M rfl cu.status u3 u4 u5 hM nu hU
  have hInit:=factor_initialize_steps A tape s hpc hs
  have hZero:=factor_zero_start_steps A tape q b hq.2.1 cq.status cq.precision cq.zero cq.two
  have hId:=factor_identity_start_steps A tape z b hz.2.1 cz.status cz.precision cz.zero cz.one cz.two
  have hLoop:=factor_loop_start_steps A tape v hv.2.1 cv.status cv.zero
  have cost:28*width^2+9*width+42=
      18+(ct+(5+((4*(2*width*width)+3)+(6+((5*width+3)+2))))) := by dsimp [ct];ring
  have he:runFrom factorProgram A tape s (28*width^2+9*width+42)=factorLoopStart v:=by
    rw [cost,runFrom_add,hInit,runFrom_add,runFrom_add,hZero,runFrom_add,runFrom_add,hId,
      runFrom_add,hLoop]
  constructor
  · rw [he];exact factor_loop_start_naturals v M nv.2
  · have last:=prefix_naturals_append A tape u v (5*width+3) 2 (M^(2^64)) rfl
      (fun t ht r=>(nv.1 t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (factor_control_prefix_naturals A tape v M 2 (by decide) hM hLiteral nv.2)
    have a:=prefix_naturals_append A tape z u 6 ((5*width+3)+2) (M^(2^64)) hId
      (factor_control_prefix_naturals A tape z M 6 (by decide) hM hLiteral nz.2) last
    have a2:=prefix_naturals_append A tape r z (4*(2*width*width)+3) (6+((5*width+3)+2)) (M^(2^64)) rfl
      (fun t ht i=>(nz.1 t ht i).trans (Nat.pow_le_pow_right (by omega) (by decide))) a
    have a3:=prefix_naturals_append A tape q r 5 ((4*(2*width*width)+3)+(6+((5*width+3)+2)))
      (M^(2^64)) hZero (factor_control_prefix_naturals A tape q M 5 (by decide) hM hLiteral nq.2) a2
    have a4:=prefix_naturals_append A tape p q ct
      (5+((4*(2*width*width)+3)+(6+((5*width+3)+2)))) (M^(2^64)) rfl
      (fun t ht i=>(nq.1 t ht i).trans (Nat.pow_le_pow_right (by omega) (by decide))) a3
    rw [cost]
    exact prefix_naturals_append A tape s p 18
      (ct+(5+((4*(2*width*width)+3)+(6+((5*width+3)+2))))) (M^(2^64)) hInit
      (factor_control_prefix_naturals A tape s M 18 (by decide) hM hLiteral hNat) a4

end SchurFormal.QRFactorVM
