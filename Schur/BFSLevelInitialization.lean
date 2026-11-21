module
public import Schur.BFSLevelPreparation
public import Schur.BFSLevelReturns
public import Schur.BFSLevelLiteralArithmetic
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The actual sweep reaches its old-block loop after the frame reset and marker
snapshot, independently of the stored data and selected precision. -/
theorem level_initialized_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (n : ℕ)
    (hpc : s.pc=controlLabel k 0 (by decide)) (hs : s.status=.running)
    (hn : s.naturals 0=n) :
    let u := projectState (initializationEmbedding k).toRegisterEmbedding 0 (entrySetupAfter k s)
    let f := runFrom (levelProgram k) A tape s (8*n*n+24*n+63)
    f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.memory=(runFrom BFSInitializationVM.initializationProgram A tape u (8*n*n+24*n+50)).memory ∧
      ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<64 →
        f.naturals r=if r.val=3 then 0 else (entrySetupAfter k s).naturals r := by
  dsimp only
  let s₁ := entrySetupAfter k s
  let T := 8*n*n+24*n+50
  let e := initializationEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s₁
  let s₂ := runFrom (levelProgram k) A tape s₁ T
  have hEntry : runFrom (levelProgram k) A tape s 11=s₁ := entry_setup_steps k A tape s hpc hs
  have hpc₁ : s₁.pc=e.labels 0 := rfl
  have hs₁ : s₁.status=.running := hs
  have hn₁ : s₁.naturals 64=n := by simpa [s₁,entrySetupAfter,Function.update_apply,Fin.ext_iff] using hn
  have hf₁ : s₁.naturals 68=s.naturals 10 := by simp [s₁,entrySetupAfter,Function.update_apply,Fin.ext_iff]
  have hm₁ : s₁.naturals 69=s.naturals 11 := by simp [s₁,entrySetupAfter,Function.update_apply,Fin.ext_iff]
  have ht₁ : s₁.naturals 70=s.naturals 12 := by simp [s₁,entrySetupAfter,Function.update_apply,Fin.ext_iff]
  obtain ⟨hCall,hLow,_⟩ := level_initialization_call k A tape s₁ n
    (s.naturals 10) (s.naturals 11) (s.naturals 12) hpc₁ hs₁ hn₁ hf₁ hm₁ ht₁
  rcases hCall with ⟨hpc₂,hR₂,hN₂,hm₂,hp₂,hb₂,hs₂⟩
  have hSource := BFSInitializationVM.initialization_entry_return A tape u n
    (s.naturals 10) (s.naturals 11) (s.naturals 12) rfl hs₁ hn₁ hf₁ hm₁ ht₁
  have hPC : s₂.pc=controlLabel k 290 (by decide) := by
    rw [hSource.1] at hpc₂
    exact hpc₂
  have hStatus : s₂.status=.running := hs₂.trans hSource.2.1
  have hPrecision : s₂.precision=s.precision := hp₂.trans hSource.2.2.1
  have hBits : s₂.usedBits=s.usedBits := hb₂.trans hSource.2.2.2.1
  let final : MachineState (levelProgram k) :=
    {s₂ with pc:=controlLabel k 12 (by decide),naturals:=Function.update s₂.naturals 3 0}
  have hFinish : runFrom (levelProgram k) A tape s₂ 2=final := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC,hStatus,final]
  have hRun : runFrom (levelProgram k) A tape s (8*n*n+24*n+63)=final := by
    have hTime : 8*n*n+24*n+63=11+T+2 := by dsimp [T]; omega
    rw [hTime,runFrom_add,runFrom_add,hEntry,hFinish]
  rw [hRun]
  refine ⟨rfl,hStatus,hPrecision,hBits,hm₂,?_⟩
  intro r hr
  change Function.update s₂.naturals 3 0 r=if r.val=3 then 0 else s₁.naturals r
  rw [Function.update_apply]
  by_cases heq : r=3
  · subst r
    simp
  · have hval : r.val≠3 := by
      intro hv
      apply heq
      apply Fin.ext
      simpa using hv
    simp only [ite_eq_right heq,ite_eq_right hval]
    exact hLow r hr

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
