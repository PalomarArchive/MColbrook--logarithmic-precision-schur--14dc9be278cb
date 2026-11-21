module
public import Schur.CheckedNewtonOrbitExecution
public import Schur.CheckedNewtonInitialSafe
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.ActualSignIteration
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem newton_entry_return {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (Y Z : Matrix (Fin m) (Fin m) ℂ)
    (hb : 2≤b) (hm : 1≤m)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (horder : s.naturals 96=m) (hy : s.naturals 97=ybase)
    (hr : s.naturals 98=rbase) (hu : s.naturals 99=ubase)
    (hx : s.naturals 100=xbase) (hw : s.naturals 101=scratch) (hN : s.naturals 102=N)
    (hlo : realValue (s.reals 32)=-(R^100/4)) (hhi : realValue (s.reals 33)=R^100/4)
    (hY : factorMemoryMatrix m s.memory ybase=Y) (storage : StorageInvariant s)
    (horbit : checkedNewtonOrbit b R Y N=some Z) :
    ∃steps,steps≤N*(16384*(m+1)^3)+12*m*m+22 ∧
      NewtonOrbitResult s (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R Z := by
  have hSafe := checkedNewtonOrbit_initial_safe b R Y Z N horbit
  obtain ⟨ti,hti,mi,pi,bi,ready⟩ := initial_guard_return A tape s b ybase rbase ubase xbase scratch N R Y
    hb hpc hs hp horder hy hr hu hx hw hN hlo hhi
    (fun i j=>congrFun (congrFun hY i) j) storage
  have ready : NewtonReady (runFrom newtonProgram A tape s ti)
      b m ybase rbase ubase xbase scratch N R 0 := by
    simpa only [hSafe,ite_true] using ready
  let p := runFrom newtonProgram A tape s ti
  have pY : factorMemoryMatrix m p.memory ybase=Y := by rw [mi];exact hY
  obtain ⟨tr,htr,rest⟩ := newton_orbit_remaining_return A tape p b ybase rbase ubase xbase scratch N R
    0 N Y Z hb hm (by omega) hyr hru hus hux hsmall ready pY hSafe horbit
  have hRun : runFrom newtonProgram A tape s (ti+tr)=runFrom newtonProgram A tape p tr := by
    rw [Operational.runFrom_add]
  refine ⟨ti+tr,by nlinarith only [hti,htr],?_⟩
  rw [hRun]
  refine ⟨rest.context,rest.storage,rest.pc,rest.iteration,rest.bits.trans bi,rest.yMatrix,?_⟩
  intro a ha
  exact (rest.memoryBelow a ha).trans (congrFun mi a)

#print axioms newton_entry_return
end SchurFormal.CheckedNewtonVM
