module
public import Schur.QRFactorSourceStep
public import Schur.QRFactorInitialization
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

structure FactorIterationInvariant (initial current : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ) (Y : Matrix (Fin width) (Fin width) ℂ) (k : ℕ) : Prop where
  context : FactorContext current b width input rbase ubase scratch
  storage : StorageInvariant current
  pc : current.pc=190
  leading : current.naturals 53=k
  bits : current.usedBits=initial.usedBits
  rMatrix : factorMemoryMatrix width current.memory rbase=(qrHouseholderStates b Y k).1
  uMatrix : factorMemoryMatrix width current.memory ubase=(qrHouseholderStates b Y k).2
  memory : ∀ a,(a<rbase ∨ rbase+2*width*width≤a) →
    (a<ubase ∨ ubase+2*width*width≤a) → FactorScratchOutside width scratch a →
    current.memory a=initial.memory a

theorem factor_iteration_initial (s q : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorInitialReturn s q b width input rbase ubase scratch) :
    FactorIterationInvariant s q b width input rbase ubase scratch
      (factorMemoryMatrix width s.memory input) 0 :=
  ⟨h.context,h.storage,h.pc,h.leading,h.bits,h.rMatrix,h.uMatrix,
    fun a hr hu _ => h.memory a hr hu⟩

theorem factor_iteration_step {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (initial s : MachineState factorProgram) (b width input rbase ubase scratch : ℕ)
    (Y : Matrix (Fin width) (Fin width) ℂ) (k : ℕ)
    (hb : 2≤b) (hm : 1≤width) (hk : k<width)
    (hru : rbase+2*width*width≤ubase)
    (hus : ubase+2*width*width+2*width≤scratch)
    (hsmall : (width : ℝ)*roundingUnit b≤1/128)
    (h : FactorIterationInvariant initial s b width input rbase ubase scratch Y k) :
    ∃ steps≤1024*(width+1)^2,
      FactorIterationInvariant initial (runFrom factorProgram A tape s steps)
        b width input rbase ubase scratch Y (k+1) := by
  let j : Fin width := ⟨k,hk⟩
  obtain ⟨steps,hbnd,ho⟩ := factor_reflector_step A tape s b width input rbase ubase scratch
    j hb hm hru hus hsmall h.context h.storage h.pc h.leading
  have rm : factorMemoryMatrix width (runFrom factorProgram A tape s steps).memory rbase=
      (qrHouseholderStates b Y (k+1)).1 := by
    rw [ho.rMatrix,h.rMatrix]
    simp only [qrHouseholderStates,dite_eq_left hk,j]
  have um : factorMemoryMatrix width (runFrom factorProgram A tape s steps).memory ubase=
      (qrHouseholderStates b Y (k+1)).2 := by
    rw [ho.uMatrix,h.rMatrix,h.uMatrix]
    simp only [qrHouseholderStates,dite_eq_left hk,j]
  exact ⟨steps,hbnd,ho.context,ho.storage,ho.pc,ho.leading,ho.bits.trans h.bits,rm,um,
    fun a hr hu hs => (ho.memory a hr hu hs).trans (h.memory a hr hu hs)⟩

theorem factor_iterations_run {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (initial s : MachineState factorProgram) (b width input rbase ubase scratch : ℕ)
    (Y : Matrix (Fin width) (Fin width) ℂ) (k l : ℕ)
    (hb : 2≤b) (hm : 1≤width)
    (hru : rbase+2*width*width≤ubase)
    (hus : ubase+2*width*width+2*width≤scratch)
    (hsmall : (width : ℝ)*roundingUnit b≤1/128) (hkl : k+l≤width)
    (h : FactorIterationInvariant initial s b width input rbase ubase scratch Y k) :
    ∃ steps≤1024*(width+1)^2*l,
      FactorIterationInvariant initial (runFrom factorProgram A tape s steps)
        b width input rbase ubase scratch Y (k+l) := by
  induction l generalizing s k with
  | zero =>
    exact ⟨0,by omega,by simpa only [runFrom,Nat.add_zero] using h⟩
  | succ l ih =>
    obtain ⟨first,hfirst,ha⟩ := factor_iteration_step A tape initial s b width input rbase ubase scratch
      Y k hb hm (by omega) hru hus hsmall h
    obtain ⟨rest,hrest,hr⟩ := ih (runFrom factorProgram A tape s first) (k+1) (by omega) ha
    refine ⟨first+rest,by rw [Nat.mul_succ];omega,?_⟩
    rw [Operational.runFrom_add]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr

end SchurFormal.QRFactorVM
