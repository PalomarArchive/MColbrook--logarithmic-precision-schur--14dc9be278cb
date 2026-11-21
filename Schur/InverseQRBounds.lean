module
public import Schur.InverseQRSetupBounds
public import Schur.InverseQRLiteralBounds
public import Schur.InverseSolveLinkedBounds
public section
namespace SchurFormal.InverseQRVM
open Operational NativeControl.Compiler QRFactorVM QRApplyVM InverseSolveVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem inverse_solve_call_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState inverseProgram) (b width rbase ubase xbase M:ℕ)
    (hpc:s.pc=1700) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 32=width) (hr:s.naturals 33=rbase)
    (hu:s.naturals 34=ubase) (hx:s.naturals 35=xbase)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hR:rbase+2*width*width≤M) (hU:ubase+2*width*width≤M) (hX:xbase+2*width*width≤M) :
    ∃steps,steps≤128*(width+1)^3 ∧
      InverseCallFrame s (runFrom inverseProgram A tape s steps) ∧
      (runFrom inverseProgram A tape s steps).pc=2000 ∧
      (∀r,(runFrom inverseProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps → ∀r,(runFrom inverseProgram A tape s u).naturals r≤M^(2^64) := by
  let e:=inverseSolveEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hSteps,pc,status,precision,bits,flag⟩:=solve_entry_all_paths A tape src b width rbase ubase xbase
    rfl hs hp hw hr hu hx
  have frame:=inverse_call_transfer e (by decide) (by intro i;change 0+i.val=i.val;omega)
    300 0 (solve_control_code 300 (by unfold SolveControl;omega)) (fun _ h=>h) A tape s steps hpc
      ⟨pc,status,precision.trans hp.symm,bits⟩
  have bounds:=linked_inverse_solve_natural_bounds e (fun _ h=>h) A tape s b width rbase ubase xbase M steps
    hpc hs hp hw hr hu hx hM hNat hR hU hX pc status
  refine ⟨steps,hSteps.trans (solve_steps_bound width),frame.1,frame.2.1,bounds.2,?_⟩
  exact fun u hu r=>(bounds.1 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem inverse_entry_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState inverseProgram) (b width input rbase ubase xbase scratch M:ℕ)
    (hb:2≤b) (hm0:1≤width)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 64=width) (hi:s.naturals 65=input)
    (hr:s.naturals 66=rbase) (hu:s.naturals 67=ubase)
    (hx:s.naturals 68=xbase) (ht:s.naturals 69=scratch)
    (storage:StorageInvariant s) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hX:xbase+2*width*width≤M) :
    ∃steps,steps≤8192*(width+1)^3 ∧
      (runFrom inverseProgram A tape s steps).pc=2100 ∧
      (runFrom inverseProgram A tape s steps).status=.running ∧
      (∀r,(runFrom inverseProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps → ∀r,(runFrom inverseProgram A tape s u).naturals r≤M^(2^64) := by
  have hS:scratch≤M:=by
    unfold applyWorkspaceEnd applyOutBase applyRightBase factorApplyWork at hend
    omega
  have hR:rbase+2*width*width≤M:=by omega
  have hU:ubase+2*width*width≤M:=by omega
  have hLiteral:=inverse_literal_bound M hM
  let p:=inverseInitialize s
  have ep:=inverse_initialize_steps A tape s hpc hs
  have cp:InverseContext p b width input rbase ubase xbase scratch:=
    inverse_initialize_context s b width input rbase ubase xbase scratch hs hp hw hi hr hu hx ht
  have np:=inverse_initialize_naturals s M hM hNat
  have pStorage:StorageInvariant p:=by
    change StorageInvariant (inverseInitialize s)
    rw [←ep];exact runFrom_storageInvariant _ A tape s storage 8
  obtain ⟨fc,hfc,fq,fpc,ff,nq,pq⟩:=inverse_factor_call_natural_bounds A tape p b width input rbase ubase scratch M
    hb hm0 hir hru hus hsmall rfl cp.status cp.precision
    (by simp [p,inverseInitialize,hw]) (by simp [p,inverseInitialize,hi])
    (by simp [p,inverseInitialize,hr]) (by simp [p,inverseInitialize,hu])
    (by simp [p,inverseInitialize,ht]) pStorage hM np hend
  let q:=runFrom inverseProgram A tape p fc
  have cq:InverseContext q b width input rbase ubase xbase scratch:=
    inverse_call_context p q b width input rbase ubase xbase scratch cp fq
  let r:=inverseSolveStart q
  have er:=inverse_solve_start_steps A tape q fpc cq.status ff cq.zero cq.one
  have cr:InverseContext r b width input rbase ubase xbase scratch:=
    inverse_solve_start_context q b width input rbase ubase xbase scratch cq
  have nr:=inverse_solve_start_naturals q M nq
  obtain ⟨sc,hsc,st,tpc,nt,pt⟩:=inverse_solve_call_natural_bounds A tape r b width rbase ubase xbase M
    rfl cr.status cr.precision (by simp [r,inverseSolveStart,cq.order])
      (by simp [r,inverseSolveStart,cq.rBase]) (by simp [r,inverseSolveStart,cq.uBase])
      (by simp [r,inverseSolveStart,cq.xBase]) hM nr hR hU hX
  let t:=runFrom inverseProgram A tape r sc
  have ct:InverseContext t b width input rbase ubase xbase scratch:=
    inverse_call_context r t b width input rbase ubase xbase scratch cr st
  have eout:runFrom inverseProgram A tape s (8+(fc+(6+(sc+2))))=inverseFinish t:=by
    rw [runFrom_add,ep,runFrom_add,runFrom_add,er,runFrom_add]
    exact inverse_finish_steps A tape t tpc ct.status ct.zero
  refine ⟨8+(fc+(6+(sc+2))),?_,?_,?_,?_,?_⟩
  · have pos:0<(width+1)^3:=by positivity
    omega
  · rw [eout];rfl
  · rw [eout];exact ct.status
  · rw [eout];exact inverse_finish_naturals t M nt
  · have last:=prefix_naturals_append A tape r t sc 2 (M^(2^64)) rfl pt
      (inverse_control_prefix_naturals A tape t M 2 (by decide) hM hLiteral nt)
    have mid:=prefix_naturals_append A tape q r 6 (sc+2) (M^(2^64)) er
      (inverse_control_prefix_naturals A tape q M 6 (by decide) hM hLiteral nq) last
    have body:=prefix_naturals_append A tape p q fc (6+(sc+2)) (M^(2^64)) rfl pq mid
    exact prefix_naturals_append A tape s p 8 (fc+(6+(sc+2))) (M^(2^64)) ep
      (inverse_control_prefix_naturals A tape s M 8 (by decide) hM hLiteral hNat) body

theorem inverse_all_naturals_bound {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState inverseProgram) (b width input rbase ubase xbase scratch M:ℕ)
    (hb:2≤b) (hm0:1≤width)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 64=width) (hi:s.naturals 65=input)
    (hr:s.naturals 66=rbase) (hu:s.naturals 67=ubase)
    (hx:s.naturals 68=xbase) (ht:s.naturals 69=scratch)
    (storage:StorageInvariant s) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hX:xbase+2*width*width≤M) :
    ∀t,∀r,(runFrom inverseProgram A tape s t).naturals r≤M^(2^64) := by
  obtain ⟨steps,hSteps,hrtn,hsr,hEnd,hPrefix⟩:=inverse_entry_natural_bounds A tape s
    b width input rbase ubase xbase scratch M hb hm0 hir hru hus hsmall hpc hs hp hw hi hr hu hx ht
      storage hM hNat hend hX
  intro t r
  by_cases hshort:t≤steps
  · exact hPrefix t hshort r
  · have hc:inverseProgram.code (runFrom inverseProgram A tape s steps).pc=.halt 0:=by
      rw [hrtn];exact inverse_code_2100
    rw [show t=steps+(t-steps) by omega,runFrom_add,runFrom_halt_naturals A tape _ 0 hc]
    exact (hEnd r).trans (Nat.le_self_pow (by decide) M)

end SchurFormal.InverseQRVM
