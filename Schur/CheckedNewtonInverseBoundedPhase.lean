module
public import Schur.CheckedNewtonAllPathInversePhase
public import Schur.CheckedNewtonInverseBoundedCall
public import Schur.CheckedNewtonNaturalControl
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.QRFactorVM SchurFormal.QRApplyVM
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem inverse_phase_all_paths_bounded {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ)
    (hb : 2≤b) (hm : 1≤m) (hj : j<N)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (ready : NewtonReady s b m ybase rbase ubase xbase scratch N R j)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hroom : applyWorkspaceEnd m (factorApplyWork m scratch)+1≤M)
    (hX : xbase+2*m*m≤M) :
    ∃steps≤8+8192*(m+1)^3,
      NewtonAllInverseResult s (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R j ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps→∀r,(runFrom newtonProgram A tape s u).naturals r≤M^(2^64) := by
  let p:=inverseStart s
  have hp:=inverse_start_steps A tape s b m ybase rbase ubase xbase scratch N R j ready hj
  have cp:=inverse_start_context s b m ybase rbase ubase xbase scratch N R ready.context
  have ip : StorageInvariant p:=by
    change StorageInvariant (inverseStart s)
    rw [←hp]
    exact runFrom_storageInvariant _ A tape s ready.storage _
  have inputs:=inverse_start_inputs s b m ybase rbase ubase xbase scratch N R ready.context
  have pNat:=inverse_start_naturals s M hNat
  obtain ⟨steps,hsteps,frame,hpc,hflag,hmemory,endNat,through⟩:=
    inverse_call_all_paths_bounded A tape p b m ybase rbase ubase xbase scratch M hb hm hyr hru hus hsmall
      rfl cp.status cp.precision inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1
      inputs.2.2.2.2.1 inputs.2.2.2.2.2.1 ip hM pNat hroom hX
  let t:=runFrom newtonProgram A tape p steps
  have execution : runFrom newtonProgram A tape s (8+steps)=t:=by rw [Operational.runFrom_add,hp]
  refine ⟨8+steps,by omega,?_,?_,?_⟩
  · rw [execution]
    refine ⟨context_call p t b m ybase rbase ubase xbase scratch N R cp frame,
      runFrom_storageInvariant _ A tape p ip _,hpc,hflag,?_,frame.bits,?_⟩
    · exact (frame.naturals 103 (by decide)).trans (inputs.2.2.2.2.2.2.trans ready.iteration)
    · intro a ha
      exact hmemory a ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  · rw [execution];exact endNat
  · exact prefix_naturals_append A tape s p 8 steps (M^(2^64)) hp
      (newton_fixed_prefix A tape s M 8 hM hNat (by decide)) through

#print axioms inverse_phase_all_paths_bounded
end SchurFormal.CheckedNewtonVM
