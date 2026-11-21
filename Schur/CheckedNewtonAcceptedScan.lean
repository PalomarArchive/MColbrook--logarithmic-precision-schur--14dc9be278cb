module
public import Schur.CheckedNewtonScanCall
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

structure AcceptedScanResult (s t : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (kind : ScanKind) : Prop where
  context : NewtonContext t b m ybase rbase ubase xbase scratch N R
  storage : StorageInvariant t
  pc : t.pc=(scanEmbedding kind).labels 12
  flag : t.naturals 9=0
  memory : t.memory=s.memory
  bits : t.usedBits=s.usedBits
  iteration : t.naturals 103=s.naturals 103

theorem accepted_scan_phase {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (kind : ScanKind) (base prep : ℕ)
    (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hc : NewtonContext s b m ybase rbase ubase xbase scratch N R) (hi : StorageInvariant s)
    (hPrep : runFrom newtonProgram A tape s prep=scanStart s ((scanEmbedding kind).labels 0) base)
    (hmem : factorMemoryMatrix m s.memory base=C) (hSafe : matrixMagnitudeSafe R C) :
    ∃steps,steps≤prep+12*m*m+5 ∧ AcceptedScanResult s (runFrom newtonProgram A tape s steps)
      b m ybase rbase ubase xbase scratch N R kind := by
  obtain ⟨steps,hsteps,ctx,storage,pc,flag,hmemory,bits,iteration⟩ :=
    scan_phase_call A tape s kind base prep b m ybase rbase ubase xbase scratch N R C hc hi hPrep
      (fun i j=>congrFun (congrFun hmem i) j)
  exact ⟨steps,hsteps,ctx,storage,pc,by simpa only [hSafe,ite_true] using flag,hmemory,bits,iteration⟩

#print axioms accepted_scan_phase
end SchurFormal.CheckedNewtonVM
