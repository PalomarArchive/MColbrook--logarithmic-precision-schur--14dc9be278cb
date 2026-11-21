module
public import Schur.NativeCompilerOnly
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {bound : (Fin 3 → ℕ) → ℕ}

theorem nodeProgram_all_naturals_bound (B : ℕ) (hB : 3 ≤ B)
    (ev : Evaluator value safe bound) (sources : Fin 3 → Fin B) (dst : Fin B)
    (hdst : 3 ≤ dst.val) (args : Fin 3 → ℕ) (hSafe : safe args)
    (hev : ∀pc,NativeOnly (ev.program.code pc))
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (nodeProgram B ev sources dst)) (hpc : s.pc=0) (hs : s.status=.running)
    (hargs : ∀i,s.naturals (nodeTable B ev (sources i))=args i)
    (D H : ℕ) (hD : 2 ≤ D) (hL : NativeLiteralBound (nodeProgram B ev sources dst) D)
    (hM : ∀r,s.naturals r ≤ D) (hDH : D^16 ≤ H)
    (hSource : ∀(u : MachineState ev.program),u.pc=0 → u.status=.running →
      (∀i,u.naturals (inputRegister ev.program i)=args i) →
      (∀r,u.naturals r ≤ D^16) →
      ∀t,∀r,(runFrom ev.program A tape u t).naturals r ≤ H) :
    ∀t,∀r,(runFrom (nodeProgram B ev sources dst) A tape s t).naturals r ≤ H^4 := by
  have hDD1 : D ≤ D^16 := Nat.le_self_pow (by decide : 16 ≠ 0) D
  have hD1H4 : D^16 ≤ H^4 :=
    hDH.trans (Nat.le_self_pow (by decide : 4 ≠ 0) H)
  have hpure:=nodeProgram_native B ev sources dst hev
  have hFirst : ∀t ≤ 4,∀r,
      (runFrom (nodeProgram B ev sources dst) A tape s t).naturals r ≤ D^16 := by
    simpa only [show (2:ℕ)^4=16 by decide] using
      runFrom_native_prefix_naturals_bound A tape s D 4 hpure hD hL hM
  let prepared:=nodePrepared B ev sources dst s
  have hPrepared : ∀r,prepared.naturals r ≤ D^16 := by
    dsimp only [prepared]
    rw [←nodePrefix_steps B ev sources dst A tape s hpc hs]
    exact hFirst 4 le_rfl
  let e:=nodeEmbedding B ev sources dst
  let src:=projectState e.toRegisterEmbedding 0 prepared
  have hsrcArgs : ∀i,src.naturals (inputRegister ev.program i)=args i :=
    fun i=>(nodePrepared_arguments B ev sources dst s i).trans (hargs i)
  have hsrcInit : ∀r,src.naturals r ≤ D^16 := fun r=>hPrepared (e.naturals r)
  have hSourceBound:=hSource src rfl hs hsrcArgs hsrcInit
  obtain ⟨ks,hks,hsrc⟩:=ev.correct args hSafe A tape src rfl hs hsrcArgs
  have hprivate : ∀i:Fin 3,∀j,e.naturals j ≠
      inputRegister (nodeProgram B ev sources dst) i := by
    intro i j heq
    have hv:=congrArg Fin.val heq
    change B+1+j.val=i.val at hv
    omega
  have hcall:=private_scalar_subroutine_call e ev.returnPC ev.output
    ev.returnCode (fun pc h=>h) hev hprivate A tape prepared ks (value args) rfl
    ⟨hsrc.pc,hsrc.status,hsrc.value⟩
  have hNativeBound:=subroutine_prefix_naturals_bound e ev.returnPC ev.output
    ev.returnCode (fun pc h=>h) A tape prepared ks H rfl hsrc.status
    (fun r=>(hPrepared r).trans hDH) (fun t ht=>hSourceBound t)
  let t1:=runFrom (nodeProgram B ev sources dst) A tape prepared ks
  let t2 : MachineState (nodeProgram B ev sources dst):={t1 with pc:=nodeSave B ev}
  have hNativeRun : runFrom (nodeProgram B ev sources dst) A tape s (4+ks)=t1 := by
    rw [runFrom_add,nodePrefix_steps B ev sources dst A tape s hpc hs]
  have hJump : runFrom (nodeProgram B ev sources dst) A tape t1 1=t2 :=
    node_return_step B ev sources dst A tape t1 hcall.1.pc hcall.1.status
  have hs2 : t2.status=.running := hcall.1.status
  have hcode : (nodeProgram B ev sources dst).code t2.pc=
      .naturalArithmetic .add (nodeTable B ev dst) (nodeNaturals B ev ev.output)
        (nodeZero B ev) (nodeReturn B ev) := node_program_save B ev sources dst
  have hSavePC : (transition (nodeProgram B ev sources dst) A tape t2).pc=nodeReturn B ev := by
    simp [transition,hs2,hcode]
  have hReturn : (runFrom (nodeProgram B ev sources dst) A tape s (4+ks+2)).pc=nodeReturn B ev := by
    rw [runFrom_add,hNativeRun,show (2:ℕ)=1+1 by decide,runFrom_add,hJump]
    exact hSavePC
  have hPost : ∀t ≤ 2,∀r,
      (runFrom (nodeProgram B ev sources dst) A tape t1 t).naturals r ≤ H^4 := by
    simpa only [show (2:ℕ)^2=4 by decide] using
      runFrom_native_prefix_naturals_bound A tape t1 H 2 hpure
        (hD.trans (hDD1.trans hDH))
        (by intro pc v k next hc;exact (hL pc v k next hc).trans (hDD1.trans hDH))
        (hNativeBound ks le_rfl)
  apply runFrom_bound_of_active_return A tape s (4+ks+2) (H^4)
    (nodeReturn B ev) 0 (node_program_return B ev sources dst) hReturn
  intro t ht r
  by_cases h4:t ≤ 4
  · exact (hFirst t h4 r).trans hD1H4
  by_cases hn:t ≤ 4+ks
  · have ht4 : 4 ≤ t := by omega
    have hrun : runFrom (nodeProgram B ev sources dst) A tape s t=
        runFrom (nodeProgram B ev sources dst) A tape prepared (t-4) := by
      nth_rw 1 [show t=4+(t-4) by omega]
      rw [runFrom_add,nodePrefix_steps B ev sources dst A tape s hpc hs]
    rw [hrun]
    exact (hNativeBound (t-4) (by omega) r).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) H)
  · have htN : 4+ks ≤ t := by omega
    have hrun : runFrom (nodeProgram B ev sources dst) A tape s t=
        runFrom (nodeProgram B ev sources dst) A tape t1 (t-(4+ks)) := by
      nth_rw 1 [show t=(4+ks)+(t-(4+ks)) by omega]
      rw [runFrom_add,hNativeRun]
    rw [hrun]
    exact hPost (t-(4+ks)) (by omega) r

#print axioms nodeProgram_all_naturals_bound
end SchurFormal.NativeControl.Compiler
