module
public import Schur.CheckedNewtonScanCall
public import Schur.CheckedNewtonScanBoundedCall
public import Schur.CheckedNewtonNaturalControl
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
theorem scan_phase_call_bounded {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (kind : ScanKind) (base prep : ℕ)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hc : NewtonContext s b m ybase rbase ubase xbase scratch N R)
    (hi : StorageInvariant s)
    (hPrep : runFrom newtonProgram A tape s prep=scanStart s ((scanEmbedding kind).labels 0) base)
    (hmem : ∀i j,memoryComplex s.memory base m i.val j.val=C i j)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hcap : base+2*m*m+1≤M) (hprep : prep≤16) :
    ∃steps,steps ≤ prep+12*m*m+5 ∧
      NewtonContext (runFrom newtonProgram A tape s steps) b m ybase rbase ubase xbase scratch N R ∧
      StorageInvariant (runFrom newtonProgram A tape s steps) ∧
      (runFrom newtonProgram A tape s steps).pc=(scanEmbedding kind).labels 12 ∧
      (runFrom newtonProgram A tape s steps).naturals 9=(if matrixMagnitudeSafe R C then 0 else 1) ∧
      (runFrom newtonProgram A tape s steps).memory=s.memory ∧
      (runFrom newtonProgram A tape s steps).usedBits=s.usedBits ∧
      (runFrom newtonProgram A tape s steps).naturals 103=s.naturals 103 ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      (∀t,t≤steps→∀r,(runFrom newtonProgram A tape s t).naturals r≤M^(2^64)) := by
  let e := scanEmbedding kind
  let p := scanStart s (e.labels 0) base
  have cp := scan_start_context s (e.labels 0) base b m ybase rbase ubase xbase scratch N R hc
  have inputs := scan_start_inputs s (e.labels 0) base b m ybase rbase ubase xbase scratch N R hc
  have hLowR : ∀i,(e.reals i).val < 32 := by
    intro i
    rw [scan_embedding_reals]
    have hi := i.isLt
    change i.val < 3 at hi
    omega
  have hLowN : ∀i,(e.naturals i).val < 96 := by
    intro i
    rw [scan_embedding_naturals]
    have hi := i.isLt
    change i.val < 10 at hi
    omega
  have n3 : e.naturals 3=(3:Fin (newtonProgram.extraNaturals+3)) :=
    Fin.ext (scan_embedding_naturals kind 3)
  have n4 : e.naturals 4=(4:Fin (newtonProgram.extraNaturals+3)) :=
    Fin.ext (scan_embedding_naturals kind 4)
  have n9 : e.naturals 9=(9:Fin (newtonProgram.extraNaturals+3)) :=
    Fin.ext (scan_embedding_naturals kind 9)
  have r0 : e.reals 0=(0:Fin newtonProgram.realRegisters) := Fin.ext (scan_embedding_reals kind 0)
  have r1 : e.reals 1=(1:Fin newtonProgram.realRegisters) := Fin.ext (scan_embedding_reals kind 1)
  have pNat:=scan_start_naturals s (e.labels 0) base M hNat (by omega)
  obtain ⟨steps,hsteps,frame,hpc,hflag,hmemory,endNat,callPrefix⟩ := scan_call_bounded e (scan_embedding_active kind)
    hLowR hLowN A tape p base R C rfl cp.status
    (by rw [n3];exact inputs.1) (by rw [n4];exact inputs.2.1)
    (by rw [r0];exact inputs.2.2.1) (by rw [r1];exact inputs.2.2.2.1) hmem M pNat hcap
  have hRun : runFrom newtonProgram A tape s (prep+steps)=runFrom newtonProgram A tape p steps := by
    rw [SchurFormal.Operational.runFrom_add,hPrep]
  refine ⟨prep+steps,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hRun]
    exact context_call p _ b m ybase rbase ubase xbase scratch N R cp frame
  · exact runFrom_storageInvariant newtonProgram A tape s hi _
  · rw [hRun];exact hpc
  · rw [hRun,←n9];exact hflag
  · rw [hRun];exact hmemory
  · rw [hRun];exact frame.bits
  · rw [hRun]
    exact (frame.naturals 103 (by decide)).trans inputs.2.2.2.2

  · rw [hRun];exact endNat
  · exact prefix_naturals_append A tape s p prep steps (M^(2^64)) hPrep
      (newton_fixed_prefix A tape s M prep hM hNat hprep)
      (fun t ht r=>(callPrefix t ht r).trans (Nat.le_self_pow (by decide) M))

#print axioms scan_phase_call_bounded
end SchurFormal.CheckedNewtonVM
