module
public import Schur.BFSInitializationControls
public import Schur.BFSInitializationCalls
public section
namespace SchurFormal.BFSInitializationVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

theorem fillSetupAfter_natural_frame (s : MachineState initializationProgram) (n base : ℕ)
    (r : Fin (initializationProgram.extraNaturals+3)) (hr : r.val<12) :
    (fillSetupAfter s n base).naturals r=s.naturals r := by
  fin_cases r <;> simp_all [fillSetupAfter,Function.update_apply]

theorem copySetupAfter_natural_frame (s : MachineState initializationProgram) (n source target : ℕ)
    (r : Fin (initializationProgram.extraNaturals+3)) (hr : r.val<12) :
    (copySetupAfter s n source target).naturals r=s.naturals r := by
  fin_cases r <;> simp_all [copySetupAfter,Function.update_apply]

/-- This return bound is independent of all stored data, precision and random bits. -/
theorem initialization_entry_return {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState initializationProgram) (n frameBase source target : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hframe : s.naturals 4=frameBase)
    (hsource : s.naturals 5=source) (htarget : s.naturals 6=target) :
    let final := runFrom initializationProgram A tape s (8*n*n+24*n+50)
    final.pc=90 ∧ final.status=.running ∧ final.precision=s.precision ∧ final.usedBits=s.usedBits ∧
      (∀r : Fin (initializationProgram.extraNaturals+3),r.val<12 → final.naturals r=s.naturals r) ∧
      ∀t,t < 8*n*n+24*n+50 → (runFrom initializationProgram A tape s t).pc≠90 := by
  dsimp only
  let TF := 4*(n*n*2)+3
  let TC := 24*(n+1)+5
  let s₁ := fillSetupAfter s n frameBase
  let s₂ := runFrom initializationProgram A tape s₁ TF
  let u₁ := projectState initializationFillEmbedding.toRegisterEmbedding 0 s₁
  have hFirst : runFrom initializationProgram A tape s 6=s₁ := fill_setup_steps A tape s n frameBase hpc hs hn hframe
  obtain ⟨hFill,hLowFill⟩ := initialization_fill_call A tape s₁ (n*n*2) frameBase rfl hs
    (by simp [s₁,fillSetupAfter,Function.update_apply])
    (by simp [s₁,fillSetupAfter,Function.update_apply])
  rcases hFill with ⟨hpcF,hRF,hNF,hmF,hpF,hbF,hsF⟩
  have hPC₂ : s₂.pc=30 := by
    rw [(FillVM.fillAfter_frame u₁ (n*n*2) frameBase).1] at hpcF
    exact hpcF
  have hStatus₂ : s₂.status=.running := hsF.trans ((FillVM.fillAfter_frame u₁ (n*n*2) frameBase).2.2.2.trans hs)
  have hPrecision₂ : s₂.precision=s.precision := hpF.trans (FillVM.fillAfter_frame u₁ (n*n*2) frameBase).2.1
  have hBits₂ : s₂.usedBits=s.usedBits := hbF.trans (FillVM.fillAfter_frame u₁ (n*n*2) frameBase).2.2.1
  let s₃ : MachineState initializationProgram := {s₂ with pc:=6}
  have hJumpF : runFrom initializationProgram A tape s₂ 1=s₃ := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC₂,hStatus₂,initialization_fill_return,s₃]
  have hN : s₃.naturals 0=n := by
    change s₂.naturals 0=n
    rw [hLowFill 0 (by decide)]
    exact (fillSetupAfter_natural_frame s n frameBase 0 (by decide)).trans hn
  have hSource : s₃.naturals 5=source := by
    change s₂.naturals 5=source
    rw [hLowFill 5 (by decide)]
    exact (fillSetupAfter_natural_frame s n frameBase 5 (by decide)).trans hsource
  have hTarget : s₃.naturals 6=target := by
    change s₂.naturals 6=target
    rw [hLowFill 6 (by decide)]
    exact (fillSetupAfter_natural_frame s n frameBase 6 (by decide)).trans htarget
  have hZero : s₃.naturals 13=0 := by
    change s₂.naturals 13=0
    rw [hLowFill 13 (by decide)]
    simp [s₁,fillSetupAfter,Function.update_apply]
  have hOne : s₃.naturals 14=1 := by
    change s₂.naturals 14=1
    rw [hLowFill 14 (by decide)]
    simp [s₁,fillSetupAfter,Function.update_apply]
  let s₄ := copySetupAfter s₃ n source target
  have hSetupC : runFrom initializationProgram A tape s₃ 10=s₄ :=
    copy_setup_steps A tape s₃ n source target rfl hStatus₂ hN hSource hTarget hZero hOne
  let u₄ := projectState initializationCopyEmbedding.toRegisterEmbedding 0 s₄
  let s₅ := runFrom initializationProgram A tape s₄ TC
  obtain ⟨hCopy,hLowCopy⟩ := initialization_copy_call A tape s₄ (snapshotConfig n source target) rfl
    (copy_setup_inputs s₃ n source target hStatus₂)
  rcases hCopy with ⟨hpcC,hRC,hNC,hmC,hpC,hbC,hsC⟩
  have hPC₅ : s₅.pc=80 := by
    rw [(CopyVM.copyAfter_frame u₄ (snapshotConfig n source target)).1] at hpcC
    exact hpcC
  have hStatus₅ : s₅.status=.running :=
    hsC.trans ((CopyVM.copyAfter_frame u₄ (snapshotConfig n source target)).2.2.2.trans hStatus₂)
  have hPrecision₅ : s₅.precision=s.precision :=
    hpC.trans ((CopyVM.copyAfter_frame u₄ (snapshotConfig n source target)).2.1.trans hPrecision₂)
  have hBits₅ : s₅.usedBits=s.usedBits :=
    hbC.trans ((CopyVM.copyAfter_frame u₄ (snapshotConfig n source target)).2.2.1.trans hBits₂)
  let s₆ : MachineState initializationProgram := {s₅ with pc:=90}
  have hJumpC : runFrom initializationProgram A tape s₅ 1=s₆ := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC₅,hStatus₅,initialization_copy_return,s₆]
  have hRun₂ : runFrom initializationProgram A tape s (6+TF)=s₂ := by rw [runFrom_add,hFirst]
  have hRun₃ : runFrom initializationProgram A tape s (6+TF+1)=s₃ := by rw [runFrom_add,hRun₂,hJumpF]
  have hRun₄ : runFrom initializationProgram A tape s (6+TF+1+10)=s₄ := by rw [runFrom_add,hRun₃,hSetupC]
  have hRun₅ : runFrom initializationProgram A tape s (6+TF+1+10+TC)=s₅ := by rw [runFrom_add,hRun₄]
  have hRun₆ : runFrom initializationProgram A tape s (6+TF+1+10+TC+1)=s₆ := by rw [runFrom_add,hRun₅,hJumpC]
  have hTime : 6+TF+1+10+TC+1=8*n*n+24*n+50 := by dsimp [TF,TC]; ring
  have hRun : runFrom initializationProgram A tape s (8*n*n+24*n+50)=s₆ := by rw [←hTime]; exact hRun₆
  have hActive : (runFrom initializationProgram A tape s (8*n*n+24*n+50)).status=.running := by rw [hRun]; exact hStatus₅
  refine ⟨by rw [hRun],hActive,?_,?_,?_,?_⟩
  · rw [hRun]; exact hPrecision₅
  · rw [hRun]; exact hBits₅
  · intro r hr
    rw [hRun]
    change s₅.naturals r=s.naturals r
    have hC : s₅.naturals r=s₄.naturals r := hLowCopy r (by omega)
    have hSetup : s₄.naturals r=s₃.naturals r := copySetupAfter_natural_frame s₃ n source target r hr
    have hF : s₃.naturals r=s₁.naturals r := hLowFill r (by omega)
    exact hC.trans (hSetup.trans (hF.trans (fillSetupAfter_natural_frame s n frameBase r hr)))
  · exact runFrom_prefix_avoids_halt A tape s _ hActive 90 0 initialization_return
end SchurFormal.BFSInitializationVM
