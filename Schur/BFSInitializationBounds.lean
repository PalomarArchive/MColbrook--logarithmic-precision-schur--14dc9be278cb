module
public import Schur.BFSInitializationExecution
public import Schur.StructuralCallBounds
public section
namespace SchurFormal.BFSInitializationVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem fill_setup_naturals (s : MachineState initializationProgram) (n base M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:base+2*n*n≤M) :
    ∀r,(fillSetupAfter s n base).naturals r≤M := by
  have hcount:n*n*2≤M:=by nlinarith [hend]
  intro r
  simp only [fillSetupAfter,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem copy_setup_naturals (s : MachineState initializationProgram) (n source target M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hn:n+1≤M) (hsource:source≤M) (htarget:target≤M) :
    ∀r,(copySetupAfter s n source target).naturals r≤M := by
  intro r
  simp only [copySetupAfter,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem initialization_entry_natural_bounds {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState initializationProgram) (n frameBase source target M : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running)
    (hn:s.naturals 0=n) (hframe:s.naturals 4=frameBase)
    (hsource:s.naturals 5=source) (htarget:s.naturals 6=target)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hframeEnd:frameBase+2*n*n≤M) (htargetEnd:target+2*(n+1)≤M)
    (hLiteral:NativeLiteralBound initializationProgram M) :
    (∀r,(runFrom initializationProgram A tape s (8*n*n+24*n+50)).naturals r≤M) ∧
    ∀t,t≤8*n*n+24*n+50 → ∀r,
      (runFrom initializationProgram A tape s t).naturals r≤M^(2^20) := by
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
  have hS1Nat:=fill_setup_naturals s n frameBase M hM hNat hframeEnd
  have hFillBounds:=linked_fill_natural_bounds initializationFillEmbedding (fun _ h=>h)
    A tape s₁ (n*n*2) frameBase M rfl hs
    (by change s₁.naturals 19=n*n*2; simp [s₁,fillSetupAfter,Function.update_apply])
    (by change s₁.naturals 20=frameBase; simp [s₁,fillSetupAfter,Function.update_apply])
    hM hS1Nat (by nlinarith [hframeEnd])
  have hS2Nat:∀r,s₂.naturals r≤M:=hFillBounds.2
  have hS3Nat:∀r,s₃.naturals r≤M:=hS2Nat
  have hS4Nat:=copy_setup_naturals s₃ n source target M hM hS3Nat
    (by omega) (by rw [←hsource];exact hNat 5) (by omega)
  have hCopyBounds:=linked_copy_natural_bounds initializationCopyEmbedding (fun _ h=>h)
    A tape s₄ (snapshotConfig n source target) M rfl
    (copy_setup_inputs s₃ n source target hStatus₂) hM hS4Nat
    (by norm_num [snapshotConfig]) (by simpa [snapshotConfig] using htargetEnd)
  have hS5Nat:∀r,s₅.naturals r≤M:=hCopyBounds.2
  constructor
  · rw [hRun]
    exact hS5Nat
  · have hSmall (u:MachineState initializationProgram) (v:ℕ) (hv:v≤20)
        (hU:∀r,u.naturals r≤M) :
        ∀t,t≤v → ∀r,(runFrom initializationProgram A tape u t).naturals r≤M^(2^20):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape u M v hM hLiteral hU t ht r).trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hv))
    have hP1:=prefix_naturals_append A tape s s₁ 6 TF (M^(2^20)) hFirst
      (hSmall s 6 (by decide) hNat)
      (fun t ht r=>(hFillBounds.1 t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide)))
    have hP2:=prefix_naturals_append A tape s s₂ (6+TF) 1 (M^(2^20)) hRun₂
      hP1 (hSmall s₂ 1 (by decide) hS2Nat)
    have hP3:=prefix_naturals_append A tape s s₃ (6+TF+1) 10 (M^(2^20)) hRun₃
      hP2 (hSmall s₃ 10 (by decide) hS3Nat)
    have hP4:=prefix_naturals_append A tape s s₄ (6+TF+1+10) TC (M^(2^20)) hRun₄
      hP3 hCopyBounds.1
    have hP5:=prefix_naturals_append A tape s s₅ (6+TF+1+10+TC) 1 (M^(2^20)) hRun₅
      hP4 (hSmall s₅ 1 (by decide) hS5Nat)
    rw [←hTime]
    exact hP5

end SchurFormal.BFSInitializationVM
