module
public import Schur.CheckedNewtonInversePhase
public import Schur.CheckedNewtonAcceptedScan
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

structure NewtonInverseGuards (s t : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ)
    (Y : Matrix (Fin m) (Fin m) ℂ) : Prop where
  context : NewtonContext t b m ybase rbase ubase xbase scratch N R
  storage : StorageInvariant t
  pc : t.pc=172
  flag : t.naturals 9=0
  iteration : t.naturals 103=j
  bits : t.usedBits=s.usedBits
  yMatrix : factorMemoryMatrix m t.memory ybase=Y
  xMatrix : factorMemoryMatrix m t.memory xbase=inverseQR b Y
  memoryBelow : ∀a,a<rbase→t.memory a=s.memory a

theorem inverse_guards_return {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (j : ℕ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (hb : 2≤b) (hm : 1≤m) (hj : j<N)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (hdiag : ∀i:Fin m,qrRoundedAbsSq b (qrHouseholderR b Y i i)≠0)
    (hU : matrixMagnitudeSafe R ((qrHouseholderStates b Y m).2))
    (hR : matrixMagnitudeSafe R (qrHouseholderR b Y))
    (hX : matrixMagnitudeSafe R (inverseQR b Y))
    (ready : NewtonReady s b m ybase rbase ubase xbase scratch N R j)
    (hY : factorMemoryMatrix m s.memory ybase=Y) :
    ∃steps,steps≤8192*(m+1)^3+36*m*m+44 ∧
      NewtonInverseGuards s (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R j Y := by
  obtain ⟨ti,hti,iv⟩ := inverse_phase_return A tape s b ybase rbase ubase xbase scratch N R j Y
    hb hm hj hyr hru hus hux hsmall hdiag ready hY
  let p := runFrom newtonProgram A tape s ti
  have prepU : runFrom newtonProgram A tape p 7=scanStart p 120 ubase := by
    have he : p.naturals 99=ubase := iv.context.uBase
    simpa only [he] using
      inverse_to_scanU A tape p iv.pc iv.context.status iv.context.zero iv.flag
  obtain ⟨tu,htu,u⟩ := accepted_scan_phase A tape p .u ubase 7 b ybase rbase ubase xbase scratch N R
    ((qrHouseholderStates b Y m).2) iv.context iv.storage prepU iv.uMatrix hU
  let q := runFrom newtonProgram A tape p tu
  have prepR : runFrom newtonProgram A tape q 7=scanStart q 140 rbase := by
    have he : q.naturals 98=rbase := u.context.rBase
    simpa only [he] using
      scanU_to_scanR A tape q u.pc u.context.status u.context.zero u.flag
  have qr : factorMemoryMatrix m q.memory rbase=qrHouseholderR b Y := by
    rw [u.memory];exact iv.rMatrix
  obtain ⟨tr,htr,r⟩ := accepted_scan_phase A tape q .r rbase 7 b ybase rbase ubase xbase scratch N R
    (qrHouseholderR b Y) u.context u.storage prepR qr hR
  let z := runFrom newtonProgram A tape q tr
  have prepX : runFrom newtonProgram A tape z 7=scanStart z 160 xbase := by
    have he : z.naturals 100=xbase := r.context.xBase
    simpa only [he] using
      scanR_to_scanX A tape z r.pc r.context.status r.context.zero r.flag
  have zx : factorMemoryMatrix m z.memory xbase=inverseQR b Y := by
    rw [r.memory,u.memory];exact iv.xMatrix
  obtain ⟨tx,htx,x⟩ := accepted_scan_phase A tape z .x xbase 7 b ybase rbase ubase xbase scratch N R
    (inverseQR b Y) r.context r.storage prepX zx hX
  let out := runFrom newtonProgram A tape z tx
  have hRun : runFrom newtonProgram A tape s (ti+tu+tr+tx)=out := by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
  refine ⟨ti+tu+tr+tx,by nlinarith,?_⟩
  rw [hRun]
  refine ⟨x.context,x.storage,x.pc,x.flag,?_,?_,?_,?_,?_⟩
  · exact x.iteration.trans (r.iteration.trans (u.iteration.trans iv.iteration))
  · exact x.bits.trans (r.bits.trans (u.bits.trans iv.bits))
  · rw [x.memory,r.memory,u.memory];exact iv.yMatrix
  · rw [x.memory,r.memory,u.memory];exact iv.xMatrix
  · intro a ha
    rw [x.memory,r.memory,u.memory]
    exact iv.memoryBelow a ha

#print axioms inverse_guards_return
end SchurFormal.CheckedNewtonVM

