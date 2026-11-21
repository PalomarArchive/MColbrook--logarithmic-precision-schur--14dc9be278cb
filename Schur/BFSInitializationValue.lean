module
public import Schur.BFSInitializationExecution
public import Schur.BFSMarkerSnapshotMemory
public section
namespace SchurFormal.BFSInitializationVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

theorem initialization_entry_memory {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState initializationProgram) (n frameBase source target : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hframe : s.naturals 4=frameBase)
    (hsource : s.naturals 5=source) (htarget : s.naturals 6=target)
    (hsep : CopyVM.Separated (snapshotConfig n source target)) :
    let first := fun addr => if frameBase ≤ addr ∧ addr < frameBase+2*n*n then s.reals 0 else s.memory addr
    (runFrom initializationProgram A tape s (8*n*n+24*n+50)).memory=
      fun addr => if target ≤ addr ∧ addr < target+2*(n+1) then first (source+(addr-target)) else first addr := by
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
  have hMemFill : s₂.memory=(FillVM.fillAfter u₁ (n*n*2) frameBase).memory := hmF
  have hFill (addr : ℕ) : s₂.memory addr=
      if frameBase ≤ addr ∧ addr < frameBase+2*n*n then s.reals 0 else s.memory addr := by
    rw [hMemFill,FillVM.fillAfter_memory]
    have hcount : n*n*2=2*n*n := by ring
    rw [hcount]
    rfl
  have hMemCopy : s₅.memory=(CopyVM.copyAfter u₄ (snapshotConfig n source target)).memory := hmC
  funext addr
  rw [hRun]
  change s₅.memory addr=_
  rw [hMemCopy,snapshot_copy_memory u₄ n source target addr hsep]
  have hCurrent (j : ℕ) : u₄.memory j=s₂.memory j := rfl
  by_cases ht : target ≤ addr ∧ addr < target+2*(n+1)
  · rw [ite_eq_left ht,ite_eq_left ht,hCurrent]
    exact hFill _
  · rw [ite_eq_right ht,ite_eq_right ht,hCurrent]
    exact hFill _
end SchurFormal.BFSInitializationVM
