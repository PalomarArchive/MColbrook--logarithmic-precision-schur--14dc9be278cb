module
public import Schur.BFSLevelSuffixSetupBounds
public import Schur.BFSLevelSuffixFinalStages
public import Schur.LinkedMatrixNaturalBounds
public import Schur.StructuralLoopCallBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_adjoint_bounded_stage {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b M : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (hpc : s.pc=controlLabel k 1124 (by decide))
    (hb : 2≤b) (hStore : StorageInvariant s) (hsep : p.frame+2*p.n*p.n≤p.adjoint)
    (Y : Matrix (Fin p.n) (Fin p.n) ℂ) (hmem : MultiplyVM.memoryMatrix p.n p.frame s.memory=Y)
    (res : SuffixNaturalResources p M)
    (literal : SchurFormal.NativeControl.Compiler.NativeLiteralBound (levelProgram k) M)
    (hNat : ∀r,s.naturals r≤M) :
    let result:=runFrom (levelProgram k) A tape s (17*p.n*p.n+10)
    SuffixCallFrame k s result ∧ SuffixContext k result b p ∧ result.pc=controlLabel k 1127 (by decide) ∧
      MultiplyVM.memoryMatrix p.n p.adjoint result.memory=star Y ∧
      (∀addr,addr<p.adjoint ∨ p.adjoint+2*p.n*p.n≤addr → result.memory addr=s.memory addr) ∧
      (∀r,result.naturals r≤M) ∧
      (∀t,t≤17*p.n*p.n+10 → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M^(2^24)) := by
  let u:=suffixSetupAfter k .adjoint s
  have eu : runFrom (levelProgram k) A tape s 3=u:=suffix_setup_steps k .adjoint A tape s hpc ctx.status ctx.zero ctx.one ctx.two
  have fu:=suffix_setup_frame k .adjoint s ctx.status
  have cu:=suffix_context_call k s u b p ctx fu
  have count : 2*p.n*p.n≤M:=by have h:=res.buffers .frame;dsimp [suffixBase] at h;nlinarith
  have uNat:=suffix_setup_natural_reset k .adjoint s p.n M ctx.order hNat count
  have childBounds:=linked_adjoint_natural_bounds (adjointEmbedding k) (fun _ h=>h) A tape u b p.n p.frame p.adjoint M
    rfl cu.status cu.precision
    (by change u.naturals 35=p.n;simp [u,suffixSetupAfter,adjointSetupAfter,ctx.order,Fin.ext_iff,level_extraNaturals])
    (by change u.naturals 36=p.frame;simp [u,suffixSetupAfter,adjointSetupAfter,ctx.frame,Fin.ext_iff,level_extraNaturals])
    (by change u.naturals 37=p.adjoint;simp [u,suffixSetupAfter,adjointSetupAfter,ctx.adjoint,Fin.ext_iff,level_extraNaturals])
    res.two uNat (by simpa [suffixBase,Nat.mul_assoc] using res.buffers .frame)
    (by simpa [suffixBase,Nat.mul_assoc] using res.buffers .adjoint)
  have us : StorageInvariant u:=by
    have st:=runFrom_storageInvariant (levelProgram k) A tape s hStore 3
    rwa [eu] at st
  have call:=suffix_adjoint_call k A tape u b p.frame p.adjoint rfl cu.status cu.precision
    (by simp [u,suffixSetupAfter,adjointSetupAfter,ctx.order,Function.update_apply,Fin.ext_iff,level_extraNaturals])
    (by simp [u,suffixSetupAfter,adjointSetupAfter,ctx.frame,Function.update_apply,Fin.ext_iff,level_extraNaturals])
    (by simp [u,suffixSetupAfter,adjointSetupAfter,ctx.adjoint,Function.update_apply,Fin.ext_iff,level_extraNaturals]) hb
    (by simpa only [Nat.mul_assoc] using hsep) us Y hmem
  let T:=17*(p.n*p.n)+6
  let g:=runFrom (levelProgram k) A tape u T
  have cg:=suffix_context_call k u g b p cu call.1
  let r : MachineState (levelProgram k):={g with pc:=controlLabel k 1127 (by decide)}
  have er : runFrom (levelProgram k) A tape g 1=r:=by
    have gp : g.pc=controlLabel k 580 (by decide):=call.2.1
    simp [runFrom,transition,gp,cg.status,level_adjoint_return,r]
  have fr : SuffixCallFrame k g r:=⟨cg.status,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have frame:=SuffixCallFrame.trans k s u r fu (SuffixCallFrame.trans k u g r call.1 fr)
  have execution : runFrom (levelProgram k) A tape s (17*p.n*p.n+10)=r:=by
    rw [show 17*p.n*p.n+10=3+(T+1) by dsimp [T];ring,Operational.runFrom_add,eu,Operational.runFrom_add,er]
  have uTail:=prefix_naturals_append A tape u g T 1 (M^(2^24)) rfl
    (fun t ht j=>(childBounds.1 t ht j).trans (Nat.pow_le_pow_right (by have h:=res.two;omega) (by decide)))
    (fun t ht j=>suffix_control_prefix_naturals k A tape g M res.two literal childBounds.2 t (by omega) j)
  have full:=prefix_naturals_append A tape s u 3 (T+1) (M^(2^24)) eu
    (fun t ht j=>suffix_control_prefix_naturals k A tape s M res.two literal hNat t (by omega) j) uTail
  rw [execution]
  refine ⟨frame,suffix_context_call k s r b p ctx frame,rfl,call.2.2.1,call.2.2.2,childBounds.2,?_⟩
  simpa only [show 3+(T+1)=17*p.n*p.n+10 by dsimp [T];ring] using full

theorem suffix_mask_bounded_stage {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b M : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (hpc : s.pc=controlLabel k 1155 (by decide))
    (res : SuffixNaturalResources p M)
    (literal : SchurFormal.NativeControl.Compiler.NativeLiteralBound (levelProgram k) M)
    (hNat : ∀r,s.naturals r≤M) :
    let result:=runFrom (levelProgram k) A tape s (10*p.n*p.n+8*p.n+11)
    SuffixCallFrame k s result ∧ SuffixContext k result b p ∧ result.pc=controlLabel k 1158 (by decide) ∧
      (∀addr,addr<p.raw ∨ p.raw+2*p.n*p.n≤addr → result.memory addr=s.memory addr) ∧
      (∀r,result.naturals r≤M) ∧
      (∀t,t≤10*p.n*p.n+8*p.n+11 → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M^(2^24)) := by
  let u:=suffixSetupAfter k .mask s
  have eu : runFrom (levelProgram k) A tape s 3=u:=suffix_setup_steps k .mask A tape s hpc ctx.status ctx.zero ctx.one ctx.two
  have fu:=suffix_setup_frame k .mask s ctx.status
  have cu:=suffix_context_call k s u b p ctx fu
  have count : 2*p.n*p.n≤M:=by have h:=res.buffers .frame;dsimp [suffixBase] at h;nlinarith
  have uNat:=suffix_setup_natural_reset k .mask s p.n M ctx.order hNat count
  have childBounds:=linked_mask_natural_bounds (maskEmbedding k) (fun _ h=>h) A tape u b p.n p.raw p.markers M
    rfl cu.status cu.precision
    (by change u.naturals 32=p.n;simp [u,suffixSetupAfter,maskSetupAfter,ctx.order,Fin.ext_iff,level_extraNaturals])
    (by change u.naturals 35=p.raw;simp [u,suffixSetupAfter,maskSetupAfter,ctx.raw,Fin.ext_iff,level_extraNaturals])
    (by change u.naturals 36=p.markers;simp [u,suffixSetupAfter,maskSetupAfter,ctx.markers,Fin.ext_iff,level_extraNaturals])
    res.two uNat (by have h:=res.buffers .raw;dsimp [suffixBase] at h;omega) (by have h:=res.markers;omega)
  have call:=suffix_mask_call k A tape u b p.n p.raw p.markers rfl cu.status cu.precision
    (by simp [u,suffixSetupAfter,maskSetupAfter,ctx.order,Function.update_apply,Fin.ext_iff,level_extraNaturals])
    (by simp [u,suffixSetupAfter,maskSetupAfter,ctx.raw,Function.update_apply,Fin.ext_iff,level_extraNaturals])
    (by simp [u,suffixSetupAfter,maskSetupAfter,ctx.markers,Function.update_apply,Fin.ext_iff,level_extraNaturals])
  let T:=(10*p.n+8)*p.n+7
  let g:=runFrom (levelProgram k) A tape u T
  have cg:=suffix_context_call k u g b p cu call.1
  let r : MachineState (levelProgram k):={g with pc:=controlLabel k 1158 (by decide)}
  have er : runFrom (levelProgram k) A tape g 1=r:=by
    have gp : g.pc=controlLabel k 530 (by decide):=call.2.1
    simp [runFrom,transition,gp,cg.status,level_mask_return,r]
  have fr : SuffixCallFrame k g r:=⟨cg.status,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have frame:=SuffixCallFrame.trans k s u r fu (SuffixCallFrame.trans k u g r call.1 fr)
  have execution : runFrom (levelProgram k) A tape s (10*p.n*p.n+8*p.n+11)=r:=by
    rw [show 10*p.n*p.n+8*p.n+11=3+(T+1) by dsimp [T];ring,Operational.runFrom_add,eu,Operational.runFrom_add,er]
  have uTail:=prefix_naturals_append A tape u g T 1 (M^(2^24)) rfl
    (fun t ht j=>(childBounds.1 t ht j).trans (Nat.pow_le_pow_right (by have h:=res.two;omega) (by decide)))
    (fun t ht j=>suffix_control_prefix_naturals k A tape g M res.two literal childBounds.2 t (by omega) j)
  have full:=prefix_naturals_append A tape s u 3 (T+1) (M^(2^24)) eu
    (fun t ht j=>suffix_control_prefix_naturals k A tape s M res.two literal hNat t (by omega) j) uTail
  rw [execution]
  refine ⟨frame,suffix_context_call k s r b p ctx frame,rfl,call.2.2,childBounds.2,?_⟩
  simpa only [show 3+(T+1)=10*p.n*p.n+8*p.n+11 by dsimp [T];ring] using full

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
