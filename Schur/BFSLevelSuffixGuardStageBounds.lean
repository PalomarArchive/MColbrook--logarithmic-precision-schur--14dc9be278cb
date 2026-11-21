module
public import Schur.BFSLevelSuffixSetupBounds
public import Schur.BFSLevelSuffixGuardBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_guard_bounded_stage {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (site : SuffixGuardSite)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b M : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p)
    (hpc : s.pc=controlLabel k (suffixSetupStart (.guard site)) (suffixSetupStart_le _))
    (C : Matrix (Fin p.n) (Fin p.n) ℂ)
    (hmem : MultiplyVM.memoryMatrix p.n (suffixGuardBase p site) s.memory=C)
    (hEnd : suffixGuardBase p site+2*p.n*p.n ≤ p.scratch)
    (res : SuffixNaturalResources p M)
    (literal : SchurFormal.NativeControl.Compiler.NativeLiteralBound (levelProgram k) M)
    (hNat : ∀r,s.naturals r≤M) :
    ∃steps ≤ 12*p.n*p.n+16,
      let result:=runFrom (levelProgram k) A tape s steps
      SuffixCallFrame k s result ∧ SuffixContext k result b p ∧
      result.pc=(if matrixMagnitudeSafe p.R C then controlLabel k (suffixGuardNext site) (suffixGuardNext_le _)
        else controlLabel k 1198 (by decide)) ∧
      (∀addr,addr ≠ p.scratch → result.memory addr=s.memory addr) ∧
      (∀r,result.naturals r≤M) ∧
      (∀t,t≤steps → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M^(2^24)) := by
  let u:=suffixSetupAfter k (.guard site) s
  have eu : runFrom (levelProgram k) A tape s 9=u:=suffix_setup_steps k (.guard site) A tape s hpc ctx.status ctx.zero ctx.one ctx.two
  have fu:=suffix_setup_frame k (.guard site) s ctx.status
  have cu:=suffix_context_call k s u b p ctx fu
  have same : ∀a,a ≠ p.scratch → u.memory a=s.memory a:=by
    intro a ha
    exact suffix_setup_memory_outside k (.guard site) s a (by simpa only [ctx.scratch] using ha)
  have count : 2*p.n*p.n≤M:=by have h:=res.buffers .frame;dsimp [suffixBase] at h;nlinarith
  have uNat:=suffix_setup_natural_reset k (.guard site) s p.n M ctx.order hNat count
  have sourceCap : suffixGuardBase p site+2*p.n*p.n+1≤M:=by
    cases site with
    | frame=>exact res.buffers .frame
    | basis=>exact res.buffers .newBasis
    | left=>exact res.buffers .left
    | raw=>exact res.buffers .raw
  have actualMemory : MultiplyVM.memoryMatrix p.n (suffixGuardBase p site) u.memory=C:=
    (suffix_matrix_scratch_frame s.memory u.memory _ _ hEnd same).trans hmem
  have upc : u.pc=(suffixGuardEmbedding k site).labels 0:=by cases site <;> rfl
  have ucount : u.naturals 35=2*p.n*p.n:=by
    cases site <;>simp [u,suffixSetupAfter,guardYSetupAfter,guardQSetupAfter,guardLeftSetupAfter,guardRawSetupAfter,ctx.order,Nat.mul_comm,Nat.mul_assoc,Function.update_apply,Fin.ext_iff,level_extraNaturals]
  have ubase : u.naturals 36=suffixGuardBase p site:=by
    cases site <;>simp [u,suffixSetupAfter,suffixGuardBase,guardYSetupAfter,guardQSetupAfter,guardLeftSetupAfter,guardRawSetupAfter,ctx.frame,ctx.newBasis,ctx.left,ctx.raw,Function.update_apply,Fin.ext_iff,level_extraNaturals]
  have ulo : realValue (u.reals 16)=-(p.R^100/4):=by
    cases site <;>simpa [u,suffixSetupAfter,guardYSetupAfter,guardQSetupAfter,guardLeftSetupAfter,guardRawSetupAfter] using ctx.lower
  have uhi : realValue (u.reals 17)=p.R^100/4:=by
    cases site <;>simpa [u,suffixSetupAfter,guardYSetupAfter,guardQSetupAfter,guardLeftSetupAfter,guardRawSetupAfter] using ctx.upper
  obtain ⟨sc,hsc,fg,gpc,gflag,gmem,greset,gthrough⟩:=suffix_guard_bounded_call k site A tape u (suffixGuardBase p site) M p.R C upc cu.status ucount ubase ulo uhi actualMemory uNat sourceCap
  let g:=runFrom (levelProgram k) A tape u sc
  have cg:=suffix_context_call k u g b p cu fg
  have currentFlag : g.naturals 41=(if matrixMagnitudeSafe p.R C then 0 else 1):=gflag
  let r:=suffixGuardDecoded k site g
  have er : runFrom (levelProgram k) A tape g 2=r:=suffix_guard_decode_steps k site A tape g cg.status cg.zero gpc
  have fr:=suffix_guard_decode_frame k site g cg.status
  have frame:=SuffixCallFrame.trans k s u r fu (SuffixCallFrame.trans k u g r fg fr)
  have execution : runFrom (levelProgram k) A tape s (9+(sc+2))=r:=by
    rw [Operational.runFrom_add,eu,Operational.runFrom_add,er]
  have gTail:=suffix_control_prefix_naturals k A tape g M res.two literal greset
  have uTail:=prefix_naturals_append A tape u g sc 2 (M^(2^24)) rfl
    (fun t ht j=>(gthrough t ht j).trans (Nat.le_self_pow (by decide) M))
    (fun t ht j=>gTail t (by omega) j)
  have full:=prefix_naturals_append A tape s u 9 (sc+2) (M^(2^24)) eu
    (fun t ht j=>suffix_control_prefix_naturals k A tape s M res.two literal hNat t (by omega) j) uTail
  refine ⟨9+(sc+2),by omega,?_⟩
  rw [execution]
  refine ⟨frame,suffix_context_call k s r b p ctx frame,?_,?_,greset,full⟩
  · by_cases accepted : matrixMagnitudeSafe p.R C <;>simp [r,suffixGuardDecoded,currentFlag,accepted]
  · intro addr ha
    exact (congrFun gmem addr).trans (same addr ha)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
