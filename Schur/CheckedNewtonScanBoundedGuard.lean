module
public import Schur.CheckedNewtonScanExceptional
public import Schur.CheckedNewtonScanBoundedPhase
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem scan_guard_return_bounded {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (kind : ScanKind) (phase : GuardPhase)
    (hlabel : (scanEmbedding kind).labels 12=guardReturn phase) (hwhich : guardFlag phase=9)
    (base prep b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hc : NewtonContext s b m ybase rbase ubase xbase scratch N R) (hi : StorageInvariant s)
    (hPrep : runFrom newtonProgram A tape s prep=scanStart s ((scanEmbedding kind).labels 0) base)
    (hmem : factorMemoryMatrix m s.memory base=C)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hcap : base+2*m*m+1≤M) (hprep : prep≤16) :
    ∃steps≤prep+12*m*m+8,
      (runFrom newtonProgram A tape s steps).memory=s.memory ∧
      (runFrom newtonProgram A tape s steps).naturals 103=s.naturals 103 ∧
      (if matrixMagnitudeSafe R C then
        AcceptedScanResult s (runFrom newtonProgram A tape s steps)
          b m ybase rbase ubase xbase scratch N R kind
       else NewtonExceptional s (runFrom newtonProgram A tape s steps)) ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      ∀t,t≤steps→∀r,(runFrom newtonProgram A tape s t).naturals r≤M^(2^64) := by
  obtain ⟨ts,hts,ctx,storage,pc,flag,memory,bits,iteration,endNat,through⟩:=scan_phase_call_bounded A tape s kind base prep
    b m ybase rbase ubase xbase scratch N R C hc hi hPrep
    (fun i j=>congrFun (congrFun hmem i) j) M hM hNat hcap hprep
  let p:=runFrom newtonProgram A tape s ts
  by_cases hSafe : matrixMagnitudeSafe R C
  · refine ⟨ts,by omega,memory,iteration,?_,endNat,through⟩
    simp only [hSafe,ite_true]
    exact ⟨ctx,storage,pc,by simpa only [hSafe,ite_true] using flag,memory,bits,iteration⟩
  · have hp : p.pc=guardReturn phase:=pc.trans hlabel
    have hbad : p.naturals (guardFlag phase)≠0:=by
      rw [hwhich]
      have hf : p.naturals 9=1:=by simpa only [hSafe,ite_false] using flag
      omega
    have he:=guard_rejected_steps A tape p phase hp ctx.status ctx.zero hbad
    have execution : runFrom newtonProgram A tape s (ts+3)=rejected p:=by
      rw [Operational.runFrom_add,he]
    refine ⟨ts+3,by omega,?_,?_,?_,?_,?_⟩
    · rw [execution];exact memory
    · rw [execution];simpa [rejected] using iteration
    · simp only [hSafe,ite_false]
      rw [execution]
      refine ⟨rfl,ctx.status,ctx.precision.trans hc.precision.symm,bits,by simp [rejected],?_⟩
      rw [←execution]
      exact runFrom_storageInvariant _ A tape s hi _
    · rw [execution];exact rejected_natural_reset p M (by omega) endNat
    · exact prefix_naturals_append A tape s p ts 3 (M^(2^64)) rfl through
        (newton_fixed_prefix A tape p M 3 hM endNat (by decide))

#print axioms scan_guard_return_bounded
end SchurFormal.CheckedNewtonVM
