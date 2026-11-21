module
public import Schur.CheckedNewtonAcceptedScan
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

structure NewtonExceptional (s t : MachineState newtonProgram) : Prop where
  pc : t.pc=2499
  status : t.status=.running
  precision : t.precision=s.precision
  bits : t.usedBits=s.usedBits
  flag : t.naturals 108=1
  storage : StorageInvariant t

theorem exceptional_transfer (s p t : MachineState newtonProgram)
    (h : NewtonExceptional p t) (hp : p.precision=s.precision) (hb : p.usedBits=s.usedBits) :
    NewtonExceptional s t :=
  ⟨h.pc,h.status,h.precision.trans hp,h.bits.trans hb,h.flag,h.storage⟩

theorem scan_guard_return {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (kind : ScanKind) (phase : GuardPhase)
    (hlabel : (scanEmbedding kind).labels 12=guardReturn phase) (hwhich : guardFlag phase=9)
    (base prep b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hc : NewtonContext s b m ybase rbase ubase xbase scratch N R) (hi : StorageInvariant s)
    (hPrep : runFrom newtonProgram A tape s prep=scanStart s ((scanEmbedding kind).labels 0) base)
    (hmem : factorMemoryMatrix m s.memory base=C) :
    ∃steps,steps≤prep+12*m*m+8 ∧
      (runFrom newtonProgram A tape s steps).memory=s.memory ∧
      (runFrom newtonProgram A tape s steps).naturals 103=s.naturals 103 ∧
      (if matrixMagnitudeSafe R C then
        AcceptedScanResult s (runFrom newtonProgram A tape s steps)
          b m ybase rbase ubase xbase scratch N R kind
       else NewtonExceptional s (runFrom newtonProgram A tape s steps)) := by
  obtain ⟨ts,hts,ctx,storage,pc,flag,memory,bits,iteration⟩ := scan_phase_call A tape s kind base prep
    b m ybase rbase ubase xbase scratch N R C hc hi hPrep
    (fun i j=>congrFun (congrFun hmem i) j)
  let p := runFrom newtonProgram A tape s ts
  by_cases hSafe : matrixMagnitudeSafe R C
  · exact ⟨ts,by omega,memory,iteration,by
      simp only [hSafe,ite_true]
      exact ⟨ctx,storage,pc,by simpa only [hSafe,ite_true] using flag,memory,bits,iteration⟩⟩
  · have hp : p.pc=guardReturn phase := pc.trans hlabel
    have hbad : p.naturals (guardFlag phase)≠0 := by
      rw [hwhich]
      have hf : p.naturals 9=1 := by simpa only [hSafe,ite_false] using flag
      omega
    have he := guard_rejected_steps A tape p phase hp ctx.status ctx.zero hbad
    have hRun : runFrom newtonProgram A tape s (ts+3)=rejected p := by
      rw [Operational.runFrom_add,he]
    refine ⟨ts+3,by omega,?_,?_,?_⟩
    · rw [hRun];exact memory
    · rw [hRun]
      simpa [rejected] using iteration
    · simp only [hSafe,ite_false]
      rw [hRun]
      refine ⟨rfl,ctx.status,ctx.precision.trans hc.precision.symm,bits,?_,?_⟩
      · simp [rejected]
      · rw [←hRun]
        exact runFrom_storageInvariant _ A tape s hi _

#print axioms exceptional_transfer
#print axioms scan_guard_return
end SchurFormal.CheckedNewtonVM
