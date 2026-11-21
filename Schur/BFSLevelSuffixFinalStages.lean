module
public import Schur.BFSLevelSuffixControl
public import Schur.BFSLevelSuffixMatrix
public import Schur.BFSLevelSuffixMask
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_adjoint_stage {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (hpc : s.pc=controlLabel k 1124 (by decide))
    (hb : 2≤b) (hStore : StorageInvariant s) (hsep : p.frame+2*p.n*p.n≤p.adjoint)
    (Y : Matrix (Fin p.n) (Fin p.n) ℂ) (hmem : MultiplyVM.memoryMatrix p.n p.frame s.memory=Y) :
    let result:=runFrom (levelProgram k) A tape s (17*p.n*p.n+10)
    SuffixCallFrame k s result ∧ SuffixContext k result b p ∧ result.pc=controlLabel k 1127 (by decide) ∧
      MultiplyVM.memoryMatrix p.n p.adjoint result.memory=star Y ∧
      ∀addr,addr<p.adjoint ∨ p.adjoint+2*p.n*p.n≤addr → result.memory addr=s.memory addr := by
  let u:=suffixSetupAfter k .adjoint s
  have eu : runFrom (levelProgram k) A tape s 3=u:=suffix_setup_steps k .adjoint A tape s hpc ctx.status ctx.zero ctx.one ctx.two
  have fu:=suffix_setup_frame k .adjoint s ctx.status
  have cu:=suffix_context_call k s u b p ctx fu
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
  rw [execution]
  exact ⟨frame,suffix_context_call k s r b p ctx frame,rfl,call.2.2.1,call.2.2.2⟩

theorem suffix_mask_stage {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (hpc : s.pc=controlLabel k 1155 (by decide)) :
    let result:=runFrom (levelProgram k) A tape s (10*p.n*p.n+8*p.n+11)
    SuffixCallFrame k s result ∧ SuffixContext k result b p ∧ result.pc=controlLabel k 1158 (by decide) ∧
      ∀addr,addr<p.raw ∨ p.raw+2*p.n*p.n≤addr → result.memory addr=s.memory addr := by
  let u:=suffixSetupAfter k .mask s
  have eu : runFrom (levelProgram k) A tape s 3=u:=suffix_setup_steps k .mask A tape s hpc ctx.status ctx.zero ctx.one ctx.two
  have fu:=suffix_setup_frame k .mask s ctx.status
  have cu:=suffix_context_call k s u b p ctx fu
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
  rw [execution]
  exact ⟨frame,suffix_context_call k s r b p ctx frame,rfl,call.2.2⟩

theorem suffix_mask_stage_value {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (hpc : s.pc=controlLabel k 1155 (by decide))
    (nodes : List BlockNode) (hsum : (nodes.map BlockNode.order).sum=p.n)
    (hsep : p.markers+p.n≤p.raw ∨ p.raw+2*p.n*p.n≤p.markers)
    (hmarkers : ∀j,j<p.n → (realValue (s.memory (p.markers+j))=0 ↔ boundaryMarker nodes j=false))
    (C : Matrix (Fin p.n) (Fin p.n) ℂ) (hmem : MultiplyVM.memoryMatrix p.n p.raw s.memory=C) :
    MultiplyVM.memoryMatrix p.n p.raw
      (runFrom (levelProgram k) A tape s (10*p.n*p.n+8*p.n+11)).memory=maskedValue nodes C := by
  let u:=suffixSetupAfter k .mask s
  have eu : runFrom (levelProgram k) A tape s 3=u:=suffix_setup_steps k .mask A tape s hpc ctx.status ctx.zero ctx.one ctx.two
  have fu:=suffix_setup_frame k .mask s ctx.status
  have cu:=suffix_context_call k s u b p ctx fu
  have source:=suffix_mask_value k A tape u b p.raw p.markers rfl cu.status cu.precision
    (by simp [u,suffixSetupAfter,maskSetupAfter,ctx.order,Function.update_apply,Fin.ext_iff,level_extraNaturals])
    (by simp [u,suffixSetupAfter,maskSetupAfter,ctx.raw,Function.update_apply,Fin.ext_iff,level_extraNaturals])
    (by simp [u,suffixSetupAfter,maskSetupAfter,ctx.markers,Function.update_apply,Fin.ext_iff,level_extraNaturals]) nodes hsum hsep hmarkers C hmem
  have g:=suffix_mask_call k A tape u b p.n p.raw p.markers rfl cu.status cu.precision
    (by simp [u,suffixSetupAfter,maskSetupAfter,ctx.order,Function.update_apply,Fin.ext_iff,level_extraNaturals])
    (by simp [u,suffixSetupAfter,maskSetupAfter,ctx.raw,Function.update_apply,Fin.ext_iff,level_extraNaturals])
    (by simp [u,suffixSetupAfter,maskSetupAfter,ctx.markers,Function.update_apply,Fin.ext_iff,level_extraNaturals])
  rw [show 10*p.n*p.n+8*p.n+11=3+(((10*p.n+8)*p.n+7)+1) by ring,
    Operational.runFrom_add,eu,Operational.runFrom_add]
  have gp : (runFrom (levelProgram k) A tape u ((10*p.n+8)*p.n+7)).pc=controlLabel k 530 (by decide):=g.2.1
  have st:=g.1.status
  have last : runFrom (levelProgram k) A tape
      (runFrom (levelProgram k) A tape u ((10*p.n+8)*p.n+7)) 1 =
      {runFrom (levelProgram k) A tape u ((10*p.n+8)*p.n+7) with pc:=controlLabel k 1158 (by decide)}:=by
    change transition (levelProgram k) A tape
      (runFrom (levelProgram k) A tape u ((10*p.n+8)*p.n+7))=_
    simp only [transition,st,gp,level_mask_return]
  rw [last]
  exact source

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
