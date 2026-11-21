module
public import Schur.CheckedNewtonAllPathKernel
public import Schur.CheckedNewtonInitialBoundedGuard
public import Schur.CheckedNewtonBoundedOrbit
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem newton_entry_all_paths_bounded {n cap m : ℕ}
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
    (storage : StorageInvariant s)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hYcap : ybase+2*m*m+1≤M) (hRcap : rbase+2*m*m+1≤M)
    (hUcap : ubase+2*m*m+1≤M) (hXcap : xbase+2*m*m+1≤M)
    (hroom : QRApplyVM.applyWorkspaceEnd m (factorApplyWork m scratch)+1≤M) :
    ∃steps,steps≤N*(32768*(m+1)^3)+12*m*m+22 ∧
      NewtonFinished s (runFrom newtonProgram A tape s steps) ∧
      (∀a,NewtonMemoryOutside m ybase rbase ubase xbase scratch a→(runFrom newtonProgram A tape s steps).memory a=s.memory a) ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom newtonProgram A tape s u).naturals r≤M^(2^64)) := by
  let C := factorMemoryMatrix m s.memory ybase
  obtain ⟨ti,hti,mi,pi,bi,ready,iNat,iThrough⟩ := initial_guard_return_bounded A tape s b ybase rbase ubase xbase scratch N R C
    hb hpc hs hp horder hy hr hu hx hw hN hlo hhi (fun _ _=>rfl) storage M hM hNat hYcap
  let p := runFrom newtonProgram A tape s ti
  by_cases hSafe : matrixMagnitudeSafe R C
  · have ready : NewtonReady p b m ybase rbase ubase xbase scratch N R 0 := by
      simpa only [hSafe,ite_true] using ready
    obtain ⟨tr,htr,rest,mr,endNat,restThrough⟩ := newton_remaining_all_paths_bounded A tape p b ybase rbase ubase xbase scratch N R
      0 N hb hm (by omega) hyr hru hus hux hsmall ready M hM iNat hYcap hRcap hUcap hXcap hroom
    have hRun : runFrom newtonProgram A tape s (ti+tr)=runFrom newtonProgram A tape p tr := by
      rw [Operational.runFrom_add]
    refine ⟨ti+tr,by nlinarith only [hti,htr],?_,?_,?_,?_⟩
    · rw [hRun]
      exact ⟨rest.pc,rest.status,rest.precision.trans pi,rest.bits.trans bi,rest.flag,rest.storage⟩
    · rw [hRun]
      intro a ha
      exact (mr a ha).trans (congrFun mi a)
    · rw [hRun];exact endNat
    · exact prefix_naturals_append A tape s p ti tr (M^(2^64)) rfl iThrough restThrough
  · have failed : p.pc=2499 ∧ p.status=.running ∧ p.naturals 108=1 := by
      simpa only [hSafe,ite_false] using ready
    refine ⟨ti,?_,⟨failed.1,failed.2.1,pi,bi,failed.2.2.le,
      runFrom_storageInvariant _ A tape s storage _⟩,?_,iNat,iThrough⟩
    · nlinarith only [hti,Nat.zero_le (N*(32768*(m+1)^3))]
    · intro a ha
      exact congrFun mi a

#print axioms newton_entry_all_paths_bounded
end SchurFormal.CheckedNewtonVM
