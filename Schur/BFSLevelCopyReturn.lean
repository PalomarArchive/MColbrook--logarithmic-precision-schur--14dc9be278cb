module
public import Schur.BFSLevelCopyCall
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem level_copy_return_data {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (c : CopyVM.Config)
    (hpc : s.pc=(copyEmbedding k).labels 0)
    (hInputs : CopyVM.Inputs (projectState (copyEmbedding k).toRegisterEmbedding 0 s) c) :
    let u := projectState (copyEmbedding k).toRegisterEmbedding 0 s
    let T := (20*c.cols+4)*c.rows+6
    let f := runFrom (levelProgram k) A tape s T
    f.pc=controlLabel k 190 (by decide) ∧ f.status=.running ∧
      f.memory=(CopyVM.copyAfter u c).memory ∧ f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 52≤r.val →
        f.naturals r=s.naturals r) ∧
      ∀r : Fin (levelProgram k).realRegisters,r.val<16 ∨ 18≤r.val → f.reals r=s.reals r := by
  dsimp only
  let u := projectState (copyEmbedding k).toRegisterEmbedding 0 s
  let T := (20*c.cols+4)*c.rows+5
  let middle := runFrom (levelProgram k) A tape s T
  obtain ⟨hrel,hNat,hReal⟩ := level_copy_call k A tape s c hpc hInputs
  rcases hrel with ⟨hMidPC,hMidReal,hMidNat,hMemory,hPrecision,hBits,hStatus⟩
  have hPC : middle.pc=controlLabel k 370 (by decide) := by
    rw [(CopyVM.copyAfter_frame u c).1] at hMidPC
    exact hMidPC
  have hRunning : middle.status=.running :=
    hStatus.trans ((CopyVM.copyAfter_frame u c).2.2.2.trans hInputs.status)
  let final : MachineState (levelProgram k) := {middle with pc:=controlLabel k 190 (by decide)}
  have hFinish : runFrom (levelProgram k) A tape middle 1=final := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC,hRunning,final]
  have hRun : runFrom (levelProgram k) A tape s ((20*c.cols+4)*c.rows+6)=final := by
    have htime : (20*c.cols+4)*c.rows+6=T+1 := rfl
    rw [htime,runFrom_add,hFinish]
  rw [hRun]
  exact ⟨rfl,hRunning,hMemory,hPrecision.trans (CopyVM.copyAfter_frame u c).2.1,
    hBits.trans (CopyVM.copyAfter_frame u c).2.2.1,hNat,hReal⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
