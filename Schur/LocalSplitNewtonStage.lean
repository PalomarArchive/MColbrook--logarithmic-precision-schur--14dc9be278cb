module
public import Schur.LocalSplitInitialization
public import Schur.LocalSplitShiftCall
public import Schur.LocalSplitNewtonPrepare
public import Schur.LocalSplitNewtonCall
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.LocalSplitWorkspace SchurFormal.CheckedNewtonVM
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_newton_stage_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (C Y : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=0) (h : SplitInputs s b p used) (storage : StorageInvariant s)
    (hC : factorMemoryMatrix p.m s.memory p.input=C) (hsep : p.input+2*p.m*p.m≤p.work)
    (horbit : ActualSignIteration.checkedNewtonOrbit b p.R
      (roundedInitialShift b p.horizontal C p.cut) p.count=some Y) :
    ∃steps,steps≤p.count*(16384*(p.m+1)^3)+31*p.m*p.m+4*p.m+76 ∧
      let t := runFrom splitProgram A tape s steps
      SplitThresholdContext t b p used ∧ t.pc=2899 ∧ t.naturals 108=0 ∧
        factorMemoryMatrix p.m t.memory p.work=Y ∧ t.usedBits=s.usedBits ∧ StorageInvariant t ∧
        ∀a,NewtonMemoryOutside p.m (yBase p.work p.m) (inverseR p.work p.m)
          (inverseU p.work p.m) (inverseX p.work p.m) (inverseScratch p.work p.m) a→
          t.memory a=s.memory a := by
  obtain ⟨ci,pi,mi,bi,i3,i4,i5,i6,i0⟩ := split_initialization_return A tape s b p used hpc h
  let i := runFrom splitProgram A tape s 35
  have iC : factorMemoryMatrix p.m i.memory p.input=C := by rw [mi];exact hC
  have ir := split_shift_call A tape i b p C pi ci.status ci.precision i3 i4 i5 i6 i0 iC hsep
  let ts := 19*p.m*p.m+4*p.m+7
  let q := runFrom splitProgram A tape i ts
  have cq := split_context_call i q b p used ci ir.1
  have qStorage : StorageInvariant q :=
    runFrom_storageInvariant _ A tape i (runFrom_storageInvariant _ A tape s storage _) _
  obtain ⟨cp,pp,mp,bp,p96,p97,p98,p99,p100,p101,p102,p32,p33⟩ :=
    split_newton_prepare A tape q b p used ir.2.1 cq hb qStorage
  let r := runFrom splitProgram A tape q 12
  have rStorage : StorageInvariant r := runFrom_storageInvariant _ A tape q qStorage _
  have rY : factorMemoryMatrix p.m r.memory (yBase p.work p.m)=
      roundedInitialShift b p.horizontal C p.cut := by
    rw [mp]
    exact ir.2.2.1
  obtain ⟨tn,htn,f,pc,flag,value,outStorage,outside⟩ :=
    split_newton_some_call A tape r b p hb hm hsmall pp cp.status cp.precision
      p96 p97 p98 p99 p100 p101 p102 p32 p33 rStorage
      (roundedInitialShift b p.horizontal C p.cut) Y rY horbit
  let out := runFrom splitProgram A tape r tn
  have hRun : runFrom splitProgram A tape s (35+ts+12+tn)=out := by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
  refine ⟨35+ts+12+tn,by dsimp [ts];nlinarith only [htn],?_⟩
  rw [hRun]
  refine ⟨split_threshold_context_call r out b p used cp f,pc,flag,value,
    f.bits.trans (bp.trans (ir.1.bits.trans bi)),outStorage,?_⟩
  intro a ha
  exact (outside a ha).trans ((congrFun mp a).trans ((ir.2.2.2 a ha.1).trans (congrFun mi a)))

#print axioms split_newton_stage_return
end SchurFormal.LocalSplitVM
