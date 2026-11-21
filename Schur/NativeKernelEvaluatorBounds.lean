module
public import Schur.NativeKernelNaturalCaps
public import Schur.NativeCompilerOnly
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {bound : (Fin 3 → ℕ) → ℕ}

theorem kernelEvaluator_all_naturals_bound
    (K : NativeKernel value safe bound) (budget : (Fin 3 → ℕ) → ℕ)
    (hcap : KernelNatCap K budget) (args : Fin 3 → ℕ) (hSafe : safe args)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (kernelProgram K)) (hpc : s.pc=0) (hs : s.status=.running)
    (hargs : ∀i,s.naturals (inputRegister (kernelProgram K) i)=args i)
    (D : ℕ) (hD : 2 ≤ D) (hL : NativeLiteralBound (kernelProgram K) D)
    (hM : ∀r,s.naturals r ≤ D) (hbudget : budget args ≤ D) :
    ∀t,∀r,(runFrom (kernelProgram K) A tape s t).naturals r ≤ (D^32)^8 := by
  let D1:=D^32
  have hDD1 : D ≤ D1 := Nat.le_self_pow (by decide : 32 ≠ 0) D
  have hD1D2 : D1 ≤ D1^8 := Nat.le_self_pow (by decide : 8 ≠ 0) D1
  have hpure:=kernelProgram_native K
  have hFirst : ∀t ≤ 5,∀r,
      (runFrom (kernelProgram K) A tape s t).naturals r ≤ D1 := by
    simpa only [D1,show (2:ℕ)^5=32 by decide] using
      runFrom_native_prefix_naturals_bound A tape s D 5 hpure hD hL hM
  let prepared:=kernelPrepared K s
  have hPrepared : ∀r,prepared.naturals r ≤ D1 := by
    dsimp only [prepared]
    rw [←kernelPrefix_steps K A tape s hpc hs]
    exact hFirst 5 le_rfl
  let src:=projectState (kernelEmbedding K).toRegisterEmbedding 0 prepared
  have hsrcArgs : ∀i,src.naturals (K.arguments i)=args i :=
    fun i=>(kernelPrepared_arguments K s i).trans (hargs i)
  have hsrcBase : src.naturals K.baseRegister=K.baseValue := kernelPrepared_base K s
  have hSource : ∀t,∀r,(runFrom K.program A tape src t).naturals r ≤ D1 :=
    hcap args hSafe A tape src rfl hs hsrcArgs hsrcBase D1
      (fun r=>hPrepared ((kernelEmbedding K).naturals r)) (hbudget.trans hDD1)
  obtain ⟨ks,hks,hsrc⟩:=K.correct args hSafe A tape src rfl hs hsrcArgs hsrcBase
  have hprivate : ∀i:Fin 3,∀j,
      (kernelEmbedding K).naturals j ≠ inputRegister (kernelProgram K) i :=
    fun i j=>kernelNative_ne_input K j i
  have hcall:=private_scalar_subroutine_call (kernelEmbedding K) K.returnPC K.output
    K.returnCode (fun pc h=>h) K.native hprivate A tape prepared ks (value args) rfl
    ⟨hsrc.pc,hsrc.status,hsrc.value⟩
  have hNativeBound:=subroutine_prefix_naturals_bound (kernelEmbedding K) K.returnPC K.output
    K.returnCode (fun pc h=>h) A tape prepared ks D1 rfl hsrc.status
    hPrepared (fun t ht=>hSource t)
  let t1:=runFrom (kernelProgram K) A tape prepared ks
  let t2 : MachineState (kernelProgram K):={t1 with pc:=kernelCopyLabel K}
  have hNativeRun : runFrom (kernelProgram K) A tape s (5+ks)=t1 := by
    rw [runFrom_add,kernelPrefix_steps K A tape s hpc hs]
  have hJump : runFrom (kernelProgram K) A tape t1 1=t2 :=
    kernel_return_step K A tape t1 hcall.1.pc hcall.1.status
  have hCopy:=kernelCopy_evaluate K A tape t2 rfl hcall.1.status
  have hTail : runFrom (kernelProgram K) A tape t1 3=
      runFrom (kernelProgram K) A tape t2 2 := by
    rw [show (3:ℕ)=1+2 by decide,runFrom_add,hJump]
  have hReturn : (runFrom (kernelProgram K) A tape s (5+ks+3)).pc=kernelReturn K := by
    rw [runFrom_add,hNativeRun,hTail]
    exact hCopy.pc
  have hPost : ∀t ≤ 3,∀r,
      (runFrom (kernelProgram K) A tape t1 t).naturals r ≤ D1^8 := by
    simpa only [show (2:ℕ)^3=8 by decide] using
      runFrom_native_prefix_naturals_bound A tape t1 D1 3 hpure (hD.trans hDD1)
        (by intro pc dst k next hc;exact (hL pc dst k next hc).trans hDD1)
        (hNativeBound ks le_rfl)
  apply runFrom_bound_of_active_return A tape s (5+ks+3) (D1^8)
    (kernelReturn K) (kernelOutput K) (kernel_program_return K) hReturn
  intro t ht r
  by_cases h5:t ≤ 5
  · exact (hFirst t h5 r).trans hD1D2
  by_cases hn:t ≤ 5+ks
  · have ht5 : 5 ≤ t := by omega
    have hrun : runFrom (kernelProgram K) A tape s t=
        runFrom (kernelProgram K) A tape prepared (t-5) := by
      nth_rw 1 [show t=5+(t-5) by omega]
      rw [runFrom_add,kernelPrefix_steps K A tape s hpc hs]
    rw [hrun]
    exact (hNativeBound (t-5) (by omega) r).trans hD1D2
  · have htN : 5+ks ≤ t := by omega
    have hrun : runFrom (kernelProgram K) A tape s t=
        runFrom (kernelProgram K) A tape t1 (t-(5+ks)) := by
      nth_rw 1 [show t=(5+ks)+(t-(5+ks)) by omega]
      rw [runFrom_add,hNativeRun]
    rw [hrun]
    exact hPost (t-(5+ks)) (by omega) r

#print axioms kernelEvaluator_all_naturals_bound
end SchurFormal.NativeControl.Compiler
