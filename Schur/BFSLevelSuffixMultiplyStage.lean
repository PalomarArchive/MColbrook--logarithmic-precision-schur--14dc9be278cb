module
public import Schur.BFSLevelSuffixControl
public import Schur.BFSLevelSuffixMatrix
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def suffixMultiplyLeft (p : SuffixData) : MultiplySite → ℕ
  | .basis=>p.basis | .left=>p.adjoint | .raw=>p.left
@[expose] def suffixMultiplyRight (p : SuffixData) : MultiplySite → ℕ
  | .basis=>p.frame | .left=>p.schur | .raw=>p.frame
@[expose] def suffixMultiplyOutput (p : SuffixData) : MultiplySite → ℕ
  | .basis=>p.newBasis | .left=>p.left | .raw=>p.raw
@[expose] def suffixMultiplyNext : MultiplySite → ℕ
  | .basis=>1114 | .left=>1131 | .raw=>1145
theorem suffixMultiplyNext_le (site : MultiplySite) : suffixMultiplyNext site≤1200 := by cases site <;>decide

@[expose] def suffixMultiplyReturned (k : LocalSplitKernel) (site : MultiplySite)
    (s : MachineState (levelProgram k)) : MachineState (levelProgram k) :=
  {s with pc:=controlLabel k (suffixMultiplyNext site) (suffixMultiplyNext_le site)}

theorem suffix_multiply_return_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (site : MultiplySite)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (hs : s.status=.running)
    (hpc : s.pc=(multiplyEmbedding k site).labels 80) :
    runFrom (levelProgram k) A tape s 1=suffixMultiplyReturned k site s := by
  cases site with
  | basis=>
    change s.pc=controlLabel k 880 (by decide) at hpc
    simp [runFrom,transition,hpc,hs,suffixMultiplyReturned,suffixMultiplyNext,level_multiplyQ_return]
  | left=>
    change s.pc=controlLabel k 980 (by decide) at hpc
    simp [runFrom,transition,hpc,hs,suffixMultiplyReturned,suffixMultiplyNext,level_multiplyLeft_return]
  | raw=>
    change s.pc=controlLabel k 1080 (by decide) at hpc
    simp [runFrom,transition,hpc,hs,suffixMultiplyReturned,suffixMultiplyNext,level_multiplyRaw_return]

theorem suffix_multiply_stage {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (site : MultiplySite)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p)
    (hpc : s.pc=controlLabel k (suffixSetupStart (.multiply site)) (suffixSetupStart_le _))
    (X Y : Matrix (Fin p.n) (Fin p.n) ℂ)
    (hleft : MultiplyVM.memoryMatrix p.n (suffixMultiplyLeft p site) s.memory=X)
    (hright : MultiplyVM.memoryMatrix p.n (suffixMultiplyRight p site) s.memory=Y)
    (ha : suffixMultiplyLeft p site+2*p.n*p.n≤suffixMultiplyOutput p site ∨
      suffixMultiplyOutput p site+2*p.n*p.n≤suffixMultiplyLeft p site)
    (hc : suffixMultiplyRight p site+2*p.n*p.n≤suffixMultiplyOutput p site ∨
      suffixMultiplyOutput p site+2*p.n*p.n≤suffixMultiplyRight p site) :
    let result:=runFrom (levelProgram k) A tape s (24*p.n^3+13*p.n^2+4*p.n+10)
    SuffixCallFrame k s result ∧ SuffixContext k result b p ∧
      result.pc=controlLabel k (suffixMultiplyNext site) (suffixMultiplyNext_le _) ∧
      MultiplyVM.memoryMatrix p.n (suffixMultiplyOutput p site) result.memory=roundedMatrixMul b X Y ∧
      ∀addr,addr<suffixMultiplyOutput p site ∨ suffixMultiplyOutput p site+2*p.n*p.n≤addr → result.memory addr=s.memory addr := by
  let e:=multiplyEmbedding k site
  let u:=suffixSetupAfter k (.multiply site) s
  have eu : runFrom (levelProgram k) A tape s 4=u:=suffix_setup_steps k (.multiply site) A tape s hpc ctx.status ctx.zero ctx.one ctx.two
  have fu:=suffix_setup_frame k (.multiply site) s ctx.status
  have cu:=suffix_context_call k s u b p ctx fu
  have memory : u.memory=s.memory:=by cases site <;>rfl
  have ready : MultiplyVM.KernelReady (projectState e.toRegisterEmbedding 0 u) b p.n
      (suffixMultiplyLeft p site) (suffixMultiplyRight p site) (suffixMultiplyOutput p site):=by
    constructor
    · rfl
    · exact cu.status
    · exact cu.precision
    · cases site <;>change u.naturals 32=p.n <;>simp [u,suffixSetupAfter,multiplyQSetupAfter,multiplyLeftSetupAfter,multiplyRawSetupAfter,ctx.order,Function.update_apply,Fin.ext_iff,level_extraNaturals]
    · cases site <;>change u.naturals 35=_ <;>simp [u,suffixSetupAfter,suffixMultiplyLeft,multiplyQSetupAfter,multiplyLeftSetupAfter,multiplyRawSetupAfter,ctx.basis,ctx.adjoint,ctx.left,Function.update_apply,Fin.ext_iff,level_extraNaturals]
    · cases site <;>change u.naturals 36=_ <;>simp [u,suffixSetupAfter,suffixMultiplyRight,multiplyQSetupAfter,multiplyLeftSetupAfter,multiplyRawSetupAfter,ctx.frame,ctx.schur,Function.update_apply,Fin.ext_iff,level_extraNaturals]
    · cases site <;>change u.naturals 37=_ <;>simp [u,suffixSetupAfter,suffixMultiplyOutput,multiplyQSetupAfter,multiplyLeftSetupAfter,multiplyRawSetupAfter,ctx.newBasis,ctx.left,ctx.raw,Function.update_apply,Fin.ext_iff,level_extraNaturals]
  have upc : u.pc=e.labels 0:=by cases site <;>rfl
  have call:=suffix_multiply_call k site A tape u b (suffixMultiplyLeft p site) (suffixMultiplyRight p site) (suffixMultiplyOutput p site)
    upc ready X Y ha hc (by rw [memory];exact hleft) (by rw [memory];exact hright)
  let T:=24*p.n^3+13*p.n^2+4*p.n+5
  let g:=runFrom (levelProgram k) A tape u T
  have cg:=suffix_context_call k u g b p cu call.1
  let r:=suffixMultiplyReturned k site g
  have er : runFrom (levelProgram k) A tape g 1=r:=suffix_multiply_return_steps k site A tape g cg.status call.2.1
  have fr : SuffixCallFrame k g r:=⟨cg.status,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have frame:=SuffixCallFrame.trans k s u r fu (SuffixCallFrame.trans k u g r call.1 fr)
  have execution : runFrom (levelProgram k) A tape s (24*p.n^3+13*p.n^2+4*p.n+10)=r:=by
    rw [show 24*p.n^3+13*p.n^2+4*p.n+10=4+(T+1) by dsimp [T];omega,
      Operational.runFrom_add,eu,Operational.runFrom_add,er]
  rw [execution]
  exact ⟨frame,suffix_context_call k s r b p ctx frame,rfl,call.2.2.1,fun addr ha=>(call.2.2.2 addr ha).trans (congrFun memory addr)⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
