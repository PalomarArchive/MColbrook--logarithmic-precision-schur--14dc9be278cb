module
public import Schur.InverseQRAllPaths
public import Schur.QRLinkedFactorBounds
public section
namespace SchurFormal.InverseQRVM
open Operational NativeControl.Compiler QRFactorVM QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

theorem inverse_initialize_naturals (s:MachineState inverseProgram) (M:ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) : ∀r,(inverseInitialize s).naturals r≤M := by
  intro r
  simp only [inverseInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem inverse_solve_start_naturals (s:MachineState inverseProgram) (M:ℕ)
    (hNat:∀r,s.naturals r≤M) : ∀r,(inverseSolveStart s).naturals r≤M := by
  intro r
  simp only [inverseSolveStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem inverse_finish_naturals (s:MachineState inverseProgram) (M:ℕ)
    (hNat:∀r,s.naturals r≤M) : ∀r,(inverseFinish s).naturals r≤M := by
  intro r
  simp only [inverseFinish,Function.update_apply]
  split_ifs <;> exact hNat _

theorem inverse_control_prefix_naturals {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState inverseProgram) (M steps:ℕ) (hsteps:steps≤16)
    (hM:2≤M) (hLiteral:NativeLiteralBound inverseProgram M) (hNat:∀r,s.naturals r≤M) :
    ∀u,u≤steps → ∀r,(runFrom inverseProgram A tape s u).naturals r≤M^(2^64) := by
  intro u hu r
  exact (runFrom_prefix_naturals_bound A tape s M 16 hM hLiteral hNat u (by omega) r).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem inverse_factor_call_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState inverseProgram) (b width input rbase ubase scratch M:ℕ)
    (hb:2≤b) (hm0:1≤width)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=100) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 48=width) (hi:s.naturals 49=input)
    (hr:s.naturals 50=rbase) (hu:s.naturals 51=ubase) (ht:s.naturals 52=scratch)
    (storage:StorageInvariant s) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M) :
    ∃steps,steps≤4096*(width+1)^3 ∧
      InverseCallFrame s (runFrom inverseProgram A tape s steps) ∧
      (runFrom inverseProgram A tape s steps).pc=1600 ∧
      (runFrom inverseProgram A tape s steps).naturals 63=0 ∧
      (∀r,(runFrom inverseProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps → ∀r,(runFrom inverseProgram A tape s u).naturals r≤M^(2^64) := by
  let e:=inverseFactorEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hSteps,ret⟩:=factor_entry_return A tape src b width input rbase ubase scratch hb hm0
    hir hru hus hsmall rfl hs hp hm hi hr hu ht (projectState_storageInvariant e.toRegisterEmbedding 0 s storage)
  have frame:=inverse_call_transfer e (by decide) (by intro i;change 0+i.val=i.val;omega)
    1500 0 factor_code_1500 (fun _ h=>h) A tape s steps hpc
      ⟨ret.pc,ret.context.status,ret.context.precision.trans hp.symm,ret.bits⟩
  have bounds:=linked_qr_factor_natural_bounds e (fun _ h=>h) A tape s b width input rbase ubase scratch M steps
    hb hm0 hir hru hus hsmall hpc hs hp hm hi hr hu ht storage hM hNat hend ret.pc ret.context.status
  refine ⟨steps,hSteps,frame.1,frame.2.1,?_,bounds.2,bounds.1⟩
  exact (frame.2.2.2 63).trans ret.context.flag

end SchurFormal.InverseQRVM
