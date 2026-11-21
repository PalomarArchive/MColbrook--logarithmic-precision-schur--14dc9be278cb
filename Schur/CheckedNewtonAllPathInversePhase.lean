module
public import Schur.CheckedNewtonAllPathInverse
public import Schur.CheckedNewtonMemoryRegion
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.QRFactorVM
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

structure NewtonAllInverseResult (s t : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ) : Prop where
  context : NewtonContext t b m ybase rbase ubase xbase scratch N R
  storage : StorageInvariant t
  pc : t.pc=2300
  flag : t.naturals 79=0 ∨ t.naturals 79=1
  iteration : t.naturals 103=j
  bits : t.usedBits=s.usedBits
  memoryOutside : ∀a,NewtonMemoryOutside m ybase rbase ubase xbase scratch a→t.memory a=s.memory a

theorem inverse_phase_all_paths {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ)
    (hb : 2≤b) (hm : 1≤m) (hj : j<N)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (ready : NewtonReady s b m ybase rbase ubase xbase scratch N R j) :
    ∃steps,steps≤8+8192*(m+1)^3 ∧
      NewtonAllInverseResult s (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R j := by
  let p := inverseStart s
  have hp := inverse_start_steps A tape s b m ybase rbase ubase xbase scratch N R j ready hj
  have cp := inverse_start_context s b m ybase rbase ubase xbase scratch N R ready.context
  have ip : StorageInvariant p := by
    change StorageInvariant (inverseStart s)
    rw [←hp]
    exact runFrom_storageInvariant _ A tape s ready.storage _
  have inputs := inverse_start_inputs s b m ybase rbase ubase xbase scratch N R ready.context
  obtain ⟨steps,hsteps,frame,hpc,hflag,hmemory⟩ :=
    inverse_call_all_paths A tape p b m ybase rbase ubase xbase scratch hb hm hyr hru hus hsmall
      rfl cp.status cp.precision inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1
      inputs.2.2.2.2.1 inputs.2.2.2.2.2.1 ip
  let t := runFrom newtonProgram A tape p steps
  have hRun : runFrom newtonProgram A tape s (8+steps)=t := by
    rw [Operational.runFrom_add,hp]
  refine ⟨8+steps,by omega,?_⟩
  rw [hRun]
  refine ⟨context_call p t b m ybase rbase ubase xbase scratch N R cp frame,
    runFrom_storageInvariant _ A tape p ip _,hpc,hflag,?_,frame.bits,?_⟩
  · exact (frame.naturals 103 (by decide)).trans (inputs.2.2.2.2.2.2.trans ready.iteration)
  · intro a ha
    exact hmemory a ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2

#print axioms inverse_phase_all_paths
end SchurFormal.CheckedNewtonVM
