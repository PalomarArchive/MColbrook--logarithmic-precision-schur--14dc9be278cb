module
public import Schur.BFSLevelSuffixSetupBounds
public import Schur.BFSLevelSuffixMultiplyStage
public import Schur.LinkedMatrixNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_multiply_bounded_stage {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (site : MultiplySite)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b M : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p)
    (hpc : s.pc=controlLabel k (suffixSetupStart (.multiply site)) (suffixSetupStart_le _))
    (X Y : Matrix (Fin p.n) (Fin p.n) ℂ)
    (hleft : MultiplyVM.memoryMatrix p.n (suffixMultiplyLeft p site) s.memory=X)
    (hright : MultiplyVM.memoryMatrix p.n (suffixMultiplyRight p site) s.memory=Y)
    (ha : suffixMultiplyLeft p site+2*p.n*p.n≤suffixMultiplyOutput p site ∨
      suffixMultiplyOutput p site+2*p.n*p.n≤suffixMultiplyLeft p site)
    (hc : suffixMultiplyRight p site+2*p.n*p.n≤suffixMultiplyOutput p site ∨
      suffixMultiplyOutput p site+2*p.n*p.n≤suffixMultiplyRight p site)
    (res : SuffixNaturalResources p M)
    (literal : SchurFormal.NativeControl.Compiler.NativeLiteralBound (levelProgram k) M)
    (hNat : ∀r,s.naturals r≤M) :
    let result:=runFrom (levelProgram k) A tape s (24*p.n^3+13*p.n^2+4*p.n+10)
    SuffixCallFrame k s result ∧ SuffixContext k result b p ∧
      result.pc=controlLabel k (suffixMultiplyNext site) (suffixMultiplyNext_le _) ∧
      MultiplyVM.memoryMatrix p.n (suffixMultiplyOutput p site) result.memory=roundedMatrixMul b X Y ∧
      (∀addr,addr<suffixMultiplyOutput p site ∨ suffixMultiplyOutput p site+2*p.n*p.n≤addr → result.memory addr=s.memory addr) ∧
      (∀r,result.naturals r≤M) ∧
      (∀t,t≤24*p.n^3+13*p.n^2+4*p.n+10 → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M^(2^24)) := by
  let e:=multiplyEmbedding k site
  let u:=suffixSetupAfter k (.multiply site) s
  have eu : runFrom (levelProgram k) A tape s 4=u:=suffix_setup_steps k (.multiply site) A tape s hpc ctx.status ctx.zero ctx.one ctx.two
  have fu:=suffix_setup_frame k (.multiply site) s ctx.status
  have count : 2*p.n*p.n≤M:=by have h:=res.buffers .frame;dsimp [suffixBase] at h;nlinarith
  have uNat:=suffix_setup_natural_reset k (.multiply site) s p.n M ctx.order hNat count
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
  have rightEnd : suffixMultiplyRight p site+2*p.n*p.n≤M:=by
    cases site with
    | basis=>have h:=res.buffers .frame;dsimp only [suffixBase] at h;dsimp only [suffixMultiplyRight,suffixMultiplyOutput];omega
    | left=>have h:=res.buffers .schur;dsimp only [suffixBase] at h;dsimp only [suffixMultiplyRight,suffixMultiplyOutput];omega
    | raw=>have h:=res.buffers .frame;dsimp only [suffixBase] at h;dsimp only [suffixMultiplyRight,suffixMultiplyOutput];omega
  have outEnd : suffixMultiplyOutput p site+2*p.n*p.n≤M:=by
    cases site with
    | basis=>have h:=res.buffers .newBasis;dsimp only [suffixBase] at h;dsimp only [suffixMultiplyRight,suffixMultiplyOutput];omega
    | left=>have h:=res.buffers .left;dsimp only [suffixBase] at h;dsimp only [suffixMultiplyRight,suffixMultiplyOutput];omega
    | raw=>have h:=res.buffers .raw;dsimp only [suffixBase] at h;dsimp only [suffixMultiplyRight,suffixMultiplyOutput];omega
  have childBounds:=linked_matrix_multiply_natural_bounds e (by intro pc hp;cases site <;>exact hp) A tape u b p.n
    (suffixMultiplyLeft p site) (suffixMultiplyRight p site) (suffixMultiplyOutput p site) M upc cu.status cu.precision
    ready.order ready.leftBase ready.rightBase ready.outputBase res.two uNat rightEnd outEnd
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
  have uTail:=prefix_naturals_append A tape u g T 1 (M^(2^24)) rfl childBounds.1
    (fun t ht j=>suffix_control_prefix_naturals k A tape g M res.two literal childBounds.2 t (by omega) j)
  have full:=prefix_naturals_append A tape s u 4 (T+1) (M^(2^24)) eu
    (fun t ht j=>suffix_control_prefix_naturals k A tape s M res.two literal hNat t (by omega) j) uTail
  rw [execution]
  refine ⟨frame,suffix_context_call k s r b p ctx frame,rfl,call.2.2.1,
    (fun addr ha=>(call.2.2.2 addr ha).trans (congrFun memory addr)),childBounds.2,?_⟩
  simpa only [show 4+(T+1)=24*p.n^3+13*p.n^2+4*p.n+10 by dsimp [T];omega] using full

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
