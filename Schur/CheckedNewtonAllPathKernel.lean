module
public import Schur.CheckedNewtonAllPathOrbit
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem newton_entry_all_paths {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (hb : 2≤b) (hm : 1≤m)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (horder : s.naturals 96=m) (hy : s.naturals 97=ybase)
    (hr : s.naturals 98=rbase) (hu : s.naturals 99=ubase)
    (hx : s.naturals 100=xbase) (hw : s.naturals 101=scratch) (hN : s.naturals 102=N)
    (hlo : realValue (s.reals 32)=-(R^100/4)) (hhi : realValue (s.reals 33)=R^100/4)
    (storage : StorageInvariant s) :
    ∃steps,steps≤N*(32768*(m+1)^3)+12*m*m+22 ∧
      NewtonFinished s (runFrom newtonProgram A tape s steps) ∧
      (∀a,NewtonMemoryOutside m ybase rbase ubase xbase scratch a→(runFrom newtonProgram A tape s steps).memory a=s.memory a) := by
  let C := factorMemoryMatrix m s.memory ybase
  obtain ⟨ti,hti,mi,pi,bi,ready⟩ := initial_guard_return A tape s b ybase rbase ubase xbase scratch N R C
    hb hpc hs hp horder hy hr hu hx hw hN hlo hhi (fun _ _=>rfl) storage
  let p := runFrom newtonProgram A tape s ti
  by_cases hSafe : matrixMagnitudeSafe R C
  · have ready : NewtonReady p b m ybase rbase ubase xbase scratch N R 0 := by
      simpa only [hSafe,ite_true] using ready
    obtain ⟨tr,htr,rest,mr⟩ := newton_remaining_all_paths A tape p b ybase rbase ubase xbase scratch N R
      0 N hb hm (by omega) hyr hru hus hux hsmall ready
    have hRun : runFrom newtonProgram A tape s (ti+tr)=runFrom newtonProgram A tape p tr := by
      rw [Operational.runFrom_add]
    refine ⟨ti+tr,by nlinarith only [hti,htr],?_,?_⟩
    · rw [hRun]
      exact ⟨rest.pc,rest.status,rest.precision.trans pi,rest.bits.trans bi,rest.flag,rest.storage⟩
    · rw [hRun]
      intro a ha
      exact (mr a ha).trans (congrFun mi a)
  · have failed : p.pc=2499 ∧ p.status=.running ∧ p.naturals 108=1 := by
      simpa only [hSafe,ite_false] using ready
    refine ⟨ti,?_,⟨failed.1,failed.2.1,pi,bi,failed.2.2.le,
      runFrom_storageInvariant _ A tape s storage _⟩,?_⟩
    · nlinarith only [hti,Nat.zero_le (N*(32768*(m+1)^3))]
    · intro a ha
      exact congrFun mi a

theorem newton_entry_all_paths_active {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (hb : 2≤b) (hm : 1≤m)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (horder : s.naturals 96=m) (hy : s.naturals 97=ybase)
    (hr : s.naturals 98=rbase) (hu : s.naturals 99=ubase)
    (hx : s.naturals 100=xbase) (hw : s.naturals 101=scratch) (hN : s.naturals 102=N)
    (hlo : realValue (s.reals 32)=-(R^100/4)) (hhi : realValue (s.reals 33)=R^100/4)
    (storage : StorageInvariant s) :
    ∃steps,steps≤N*(32768*(m+1)^3)+12*m*m+22 ∧
      NewtonFinished s (runFrom newtonProgram A tape s steps) ∧
      (∀a,NewtonMemoryOutside m ybase rbase ubase xbase scratch a→(runFrom newtonProgram A tape s steps).memory a=s.memory a) ∧
      ∀u,u<steps→(runFrom newtonProgram A tape s u).pc≠2499 := by
  obtain ⟨steps,hsteps,result,frame⟩ := newton_entry_all_paths A tape s b ybase rbase ubase xbase scratch N R
    hb hm hyr hru hus hux hsmall hpc hs hp horder hy hr hu hx hw hN hlo hhi storage
  exact ⟨steps,hsteps,result,frame,runFrom_prefix_avoids_halt A tape s steps result.status
    2499 0 newton_program_return⟩

#print axioms newton_entry_all_paths
#print axioms newton_entry_all_paths_active
end SchurFormal.CheckedNewtonVM
