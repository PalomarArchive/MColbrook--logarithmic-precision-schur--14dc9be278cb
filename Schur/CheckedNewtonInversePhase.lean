module
public import Schur.CheckedNewtonInverseStart
public import Schur.CheckedNewtonSource
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem memory_matrix_eq_of_below (m base limit : ℕ) (initial current : ℕ→BinaryFloat)
    (hroom : base+2*m*m ≤ limit) (hframe : ∀a,a<limit→current a=initial a) :
    factorMemoryMatrix m current base=factorMemoryMatrix m initial base := by
  funext i j
  obtain ⟨hlo,hhi⟩ := address_bounds (base:=base) i.isLt j.isLt
  simp only [factorMemoryMatrix,memoryComplex]
  rw [hframe _ (by omega),hframe _ (by omega)]

structure NewtonInverseResult (s t : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ)
    (Y : Matrix (Fin m) (Fin m) ℂ) : Prop where
  context : NewtonContext t b m ybase rbase ubase xbase scratch N R
  storage : StorageInvariant t
  pc : t.pc=2300
  flag : t.naturals 79=0
  iteration : t.naturals 103=j
  bits : t.usedBits=s.usedBits
  yMatrix : factorMemoryMatrix m t.memory ybase=Y
  rMatrix : factorMemoryMatrix m t.memory rbase=qrHouseholderR b Y
  uMatrix : factorMemoryMatrix m t.memory ubase=(qrHouseholderStates b Y m).2
  xMatrix : factorMemoryMatrix m t.memory xbase=inverseQR b Y
  memoryBelow : ∀a,a<rbase→t.memory a=s.memory a

theorem inverse_phase_return {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (j : ℕ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (hb : 2≤b) (hm : 1≤m) (hj : j<N)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (hdiag : ∀i:Fin m,qrRoundedAbsSq b (qrHouseholderR b Y i i)≠0)
    (ready : NewtonReady s b m ybase rbase ubase xbase scratch N R j)
    (hY : factorMemoryMatrix m s.memory ybase=Y) :
    ∃steps,steps≤8+8192*(m+1)^3 ∧
      NewtonInverseResult s (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R j Y := by
  let p := inverseStart s
  have hp := inverse_start_steps A tape s b m ybase rbase ubase xbase scratch N R j ready hj
  have cp := inverse_start_context s b m ybase rbase ubase xbase scratch N R ready.context
  have ip : StorageInvariant p := by
    change StorageInvariant (inverseStart s)
    rw [←hp]
    exact runFrom_storageInvariant _ A tape s ready.storage _
  have inputs := inverse_start_inputs s b m ybase rbase ubase xbase scratch N R ready.context
  have hYP : factorMemoryMatrix m p.memory ybase=Y := hY
  obtain ⟨steps,hsteps,frame,hpc,hflag,hr,hu,hx,hmemory⟩ :=
    inverse_call A tape p b m ybase rbase ubase xbase scratch hb hm hyr hru hus hux hsmall
      (by simpa only [hYP] using hdiag) rfl cp.status cp.precision
      inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1 inputs.2.2.2.2.1 inputs.2.2.2.2.2.1 ip
  let t := runFrom newtonProgram A tape p steps
  have hRun : runFrom newtonProgram A tape s (8+steps)=t := by
    rw [Operational.runFrom_add,hp]
  have hbelow : ∀a,a<rbase→t.memory a=s.memory a := by
    intro a ha
    exact hmemory a (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨8+steps,by omega,?_⟩
  rw [hRun]
  refine ⟨context_call p t b m ybase rbase ubase xbase scratch N R cp frame,
    runFrom_storageInvariant _ A tape p ip _,hpc,hflag,?_,frame.bits,?_,?_,?_,?_,hbelow⟩
  · exact (frame.naturals 103 (by decide)).trans (inputs.2.2.2.2.2.2.trans ready.iteration)
  · exact (memory_matrix_eq_of_below m ybase rbase s.memory t.memory hyr hbelow).trans hY
  · simpa only [hYP] using hr
  · simpa only [hYP] using hu
  · simpa only [hYP] using hx

#print axioms memory_matrix_eq_of_below
#print axioms inverse_phase_return
end SchurFormal.CheckedNewtonVM
