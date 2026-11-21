module
public import Schur.CheckedNewtonScanPhases
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

inductive ScanKind where
  | initial | u | r | x | y

@[expose] def scanEmbedding : ScanKind→SubroutineEmbedding MagnitudeScanVM.scanProgram newtonProgram
  | .initial=>initialScanEmbedding | .u=>scanUEmbedding | .r=>scanREmbedding
  | .x=>scanXEmbedding | .y=>scanYEmbedding

theorem scan_embedding_reals (kind : ScanKind) (i : Fin MagnitudeScanVM.scanProgram.realRegisters) :
    ((scanEmbedding kind).reals i).val=i.val := by
  cases kind <;> change 0+i.val=i.val <;> omega

theorem scan_embedding_naturals (kind : ScanKind) (i : Fin (MagnitudeScanVM.scanProgram.extraNaturals+3)) :
    ((scanEmbedding kind).naturals i).val=i.val := by
  cases kind <;> change 0+i.val=i.val <;> omega

theorem scan_embedding_active (kind : ScanKind) (pc : Fin (MagnitudeScanVM.scanProgram.extraLabels+1))
    (hpc : pc ≠ 12) : (scanEmbedding kind).active pc := by
  cases kind <;> exact hpc

theorem scan_phase_call {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (kind : ScanKind) (base prep : ℕ)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hc : NewtonContext s b m ybase rbase ubase xbase scratch N R)
    (hi : StorageInvariant s)
    (hPrep : runFrom newtonProgram A tape s prep=scanStart s ((scanEmbedding kind).labels 0) base)
    (hmem : ∀i j,memoryComplex s.memory base m i.val j.val=C i j) :
    ∃steps,steps ≤ prep+12*m*m+5 ∧
      NewtonContext (runFrom newtonProgram A tape s steps) b m ybase rbase ubase xbase scratch N R ∧
      StorageInvariant (runFrom newtonProgram A tape s steps) ∧
      (runFrom newtonProgram A tape s steps).pc=(scanEmbedding kind).labels 12 ∧
      (runFrom newtonProgram A tape s steps).naturals 9=(if matrixMagnitudeSafe R C then 0 else 1) ∧
      (runFrom newtonProgram A tape s steps).memory=s.memory ∧
      (runFrom newtonProgram A tape s steps).usedBits=s.usedBits ∧
      (runFrom newtonProgram A tape s steps).naturals 103=s.naturals 103 := by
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
  obtain ⟨steps,hsteps,frame,hpc,hflag,hmemory⟩ := scan_call e (scan_embedding_active kind)
    hLowR hLowN A tape p base R C rfl cp.status
    (by rw [n3];exact inputs.1) (by rw [n4];exact inputs.2.1)
    (by rw [r0];exact inputs.2.2.1) (by rw [r1];exact inputs.2.2.2.1) hmem
  have hRun : runFrom newtonProgram A tape s (prep+steps)=runFrom newtonProgram A tape p steps := by
    rw [SchurFormal.Operational.runFrom_add,hPrep]
  refine ⟨prep+steps,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hRun]
    exact context_call p _ b m ybase rbase ubase xbase scratch N R cp frame
  · exact runFrom_storageInvariant newtonProgram A tape s hi _
  · rw [hRun];exact hpc
  · rw [hRun,←n9];exact hflag
  · rw [hRun];exact hmemory
  · rw [hRun];exact frame.bits
  · rw [hRun]
    exact (frame.naturals 103 (by decide)).trans inputs.2.2.2.2

#print axioms scan_embedding_reals
#print axioms scan_embedding_naturals
#print axioms scan_embedding_active
#print axioms scan_phase_call
end SchurFormal.CheckedNewtonVM
