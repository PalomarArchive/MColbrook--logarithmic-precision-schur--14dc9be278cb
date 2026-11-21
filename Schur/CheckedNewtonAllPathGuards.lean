module
public import Schur.CheckedNewtonAllPathInversePhase
public import Schur.CheckedNewtonScanExceptional
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

structure NewtonPostInverseReady (s t : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ) : Prop where
  context : NewtonContext t b m ybase rbase ubase xbase scratch N R
  storage : StorageInvariant t
  pc : t.pc=172
  flag : t.naturals 9=0
  iteration : t.naturals 103=j
  bits : t.usedBits=s.usedBits
  memoryOutside : ∀a,NewtonMemoryOutside m ybase rbase ubase xbase scratch a→t.memory a=s.memory a

theorem inverse_guards_all_paths {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ)
    (hb : 2≤b) (hm : 1≤m) (hj : j<N)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (ready : NewtonReady s b m ybase rbase ubase xbase scratch N R j) :
    ∃steps,steps≤8192*(m+1)^3+36*m*m+53 ∧
      (∀a,NewtonMemoryOutside m ybase rbase ubase xbase scratch a→(runFrom newtonProgram A tape s steps).memory a=s.memory a) ∧
      (NewtonPostInverseReady s (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R j ∨
       NewtonExceptional s (runFrom newtonProgram A tape s steps)) := by
  obtain ⟨ti,hti,iv⟩ := inverse_phase_all_paths A tape s b ybase rbase ubase xbase scratch N R j
    hb hm hj hyr hru hus hux hsmall ready
  let p := runFrom newtonProgram A tape s ti
  by_cases hz : p.naturals 79=0
  · have prepU : runFrom newtonProgram A tape p 7=scanStart p 120 ubase := by
      have he : p.naturals 99=ubase := iv.context.uBase
      simpa only [he] using inverse_to_scanU A tape p iv.pc iv.context.status iv.context.zero hz
    let U := factorMemoryMatrix m p.memory ubase
    obtain ⟨tu,htu,mu,cu,u⟩ := scan_guard_return A tape p .u .u rfl rfl ubase 7
      b ybase rbase ubase xbase scratch N R U iv.context iv.storage prepU rfl
    let q := runFrom newtonProgram A tape p tu
    have hqRun : runFrom newtonProgram A tape s (ti+tu)=q := by rw [Operational.runFrom_add]
    by_cases hU : matrixMagnitudeSafe R U
    · have u : AcceptedScanResult p q b m ybase rbase ubase xbase scratch N R .u := by
        simpa only [hU,ite_true] using u
      have prepR : runFrom newtonProgram A tape q 7=scanStart q 140 rbase := by
        have he : q.naturals 98=rbase := u.context.rBase
        simpa only [he] using scanU_to_scanR A tape q u.pc u.context.status u.context.zero u.flag
      let T := factorMemoryMatrix m q.memory rbase
      obtain ⟨tr,htr,mr,cr,r⟩ := scan_guard_return A tape q .r .r rfl rfl rbase 7
        b ybase rbase ubase xbase scratch N R T u.context u.storage prepR rfl
      let z := runFrom newtonProgram A tape q tr
      have hzRun : runFrom newtonProgram A tape s (ti+tu+tr)=z := by
        rw [Operational.runFrom_add,hqRun]
      by_cases hR : matrixMagnitudeSafe R T
      · have r : AcceptedScanResult q z b m ybase rbase ubase xbase scratch N R .r := by
          simpa only [hR,ite_true] using r
        have prepX : runFrom newtonProgram A tape z 7=scanStart z 160 xbase := by
          have he : z.naturals 100=xbase := r.context.xBase
          simpa only [he] using scanR_to_scanX A tape z r.pc r.context.status r.context.zero r.flag
        let X := factorMemoryMatrix m z.memory xbase
        obtain ⟨tx,htx,mx,cx,x⟩ := scan_guard_return A tape z .x .x rfl rfl xbase 7
          b ybase rbase ubase xbase scratch N R X r.context r.storage prepX rfl
        let out := runFrom newtonProgram A tape z tx
        have hRun : runFrom newtonProgram A tape s (ti+tu+tr+tx)=out := by
          rw [Operational.runFrom_add,hzRun]
        refine ⟨ti+tu+tr+tx,by nlinarith only [hti,htu,htr,htx],?_,?_⟩
        · rw [hRun]
          intro a ha
          rw [mx,mr,mu]
          exact iv.memoryOutside a ha
        · rw [hRun]
          by_cases hX : matrixMagnitudeSafe R X
          · have x : AcceptedScanResult z out b m ybase rbase ubase xbase scratch N R .x := by
              simpa only [hX,ite_true] using x
            exact Or.inl ⟨x.context,x.storage,x.pc,x.flag,
              x.iteration.trans (r.iteration.trans (u.iteration.trans iv.iteration)),
              x.bits.trans (r.bits.trans (u.bits.trans iv.bits)),by
                intro a ha;rw [mx,mr,mu];exact iv.memoryOutside a ha⟩
          · have x : NewtonExceptional z out := by simpa only [hX,ite_false] using x
            exact Or.inr (exceptional_transfer s z out x
              (r.context.precision.trans ready.context.precision.symm)
              (r.bits.trans (u.bits.trans iv.bits)))
      · have r : NewtonExceptional q z := by simpa only [hR,ite_false] using r
        refine ⟨ti+tu+tr,by nlinarith only [hti,htu,htr,Nat.zero_le (m*m)],?_,?_⟩
        · rw [hzRun]
          intro a ha;rw [mr,mu];exact iv.memoryOutside a ha
        · rw [hzRun]
          exact Or.inr (exceptional_transfer s q z r
            (u.context.precision.trans ready.context.precision.symm) (u.bits.trans iv.bits))
    · have u : NewtonExceptional p q := by simpa only [hU,ite_false] using u
      refine ⟨ti+tu,by nlinarith only [hti,htu,Nat.zero_le (m*m)],?_,?_⟩
      · rw [hqRun]
        intro a ha;rw [mu];exact iv.memoryOutside a ha
      · rw [hqRun]
        exact Or.inr (exceptional_transfer s p q u
          (iv.context.precision.trans ready.context.precision.symm) iv.bits)
  · have he := guard_rejected_steps A tape p .inverse iv.pc iv.context.status iv.context.zero hz
    have hRun : runFrom newtonProgram A tape s (ti+3)=rejected p := by
      rw [Operational.runFrom_add,he]
    refine ⟨ti+3,by nlinarith only [hti,Nat.zero_le (m*m)],?_,?_⟩
    · rw [hRun]
      exact iv.memoryOutside
    · rw [hRun]
      refine Or.inr ⟨rfl,iv.context.status,iv.context.precision.trans ready.context.precision.symm,
        iv.bits,by simp [rejected],?_⟩
      rw [←hRun]
      exact runFrom_storageInvariant _ A tape s ready.storage _

#print axioms inverse_guards_all_paths
end SchurFormal.CheckedNewtonVM
