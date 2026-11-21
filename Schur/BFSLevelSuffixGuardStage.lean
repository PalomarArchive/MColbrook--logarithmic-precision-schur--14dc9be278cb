module
public import Schur.BFSLevelSuffixControl
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def suffixGuardBase (p : SuffixData) : SuffixGuardSite → ℕ
  | .frame=>p.frame | .basis=>p.newBasis | .left=>p.left | .raw=>p.raw

theorem suffix_matrix_scratch_frame {n : ℕ} (before after : ℕ → BinaryFloat)
    (base scratch : ℕ) (hEnd : base+2*n*n ≤ scratch)
    (same : ∀a,a ≠ scratch → after a=before a) :
    MultiplyVM.memoryMatrix n base after=MultiplyVM.memoryMatrix n base before := by
  funext i j
  have ha:=MultiplyVM.address_bounds (base:=base) i.isLt j.isLt
  apply Complex.ext
  · change realValue (after (MultiplyVM.address base n i.val j.val))=_
    rw [same _ (by omega)]
    rfl
  · change realValue (after (MultiplyVM.address base n i.val j.val+1))=_
    rw [same _ (by omega)]
    rfl

theorem suffix_guard_stage {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (site : SuffixGuardSite)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p)
    (hpc : s.pc=controlLabel k (suffixSetupStart (.guard site)) (suffixSetupStart_le _))
    (C : Matrix (Fin p.n) (Fin p.n) ℂ)
    (hmem : MultiplyVM.memoryMatrix p.n (suffixGuardBase p site) s.memory=C)
    (hEnd : suffixGuardBase p site+2*p.n*p.n ≤ p.scratch) :
    ∃steps ≤ 12*p.n*p.n+16,
      let result:=runFrom (levelProgram k) A tape s steps
      SuffixCallFrame k s result ∧ SuffixContext k result b p ∧
      result.pc=(if matrixMagnitudeSafe p.R C then controlLabel k (suffixGuardNext site) (suffixGuardNext_le _)
        else controlLabel k 1198 (by decide)) ∧
      ∀addr,addr ≠ p.scratch → result.memory addr=s.memory addr := by
  let u:=suffixSetupAfter k (.guard site) s
  have eu : runFrom (levelProgram k) A tape s 9=u:=suffix_setup_steps k (.guard site) A tape s hpc ctx.status ctx.zero ctx.one ctx.two
  have fu:=suffix_setup_frame k (.guard site) s ctx.status
  have cu:=suffix_context_call k s u b p ctx fu
  have same : ∀a,a ≠ p.scratch → u.memory a=s.memory a:=by
    intro a ha
    exact suffix_setup_memory_outside k (.guard site) s a (by simpa only [ctx.scratch] using ha)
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
  obtain ⟨sc,hsc,fg,gpc,gflag,gmem⟩:=suffix_guard_call k site A tape u (suffixGuardBase p site) p.R C upc cu.status ucount ubase ulo uhi actualMemory
  let g:=runFrom (levelProgram k) A tape u sc
  have cg:=suffix_context_call k u g b p cu fg
  have currentFlag : g.naturals 41=(if matrixMagnitudeSafe p.R C then 0 else 1):=gflag
  let r:=suffixGuardDecoded k site g
  have er : runFrom (levelProgram k) A tape g 2=r:=suffix_guard_decode_steps k site A tape g cg.status cg.zero gpc
  have fr:=suffix_guard_decode_frame k site g cg.status
  have frame:=SuffixCallFrame.trans k s u r fu (SuffixCallFrame.trans k u g r fg fr)
  have execution : runFrom (levelProgram k) A tape s (9+(sc+2))=r:=by
    rw [Operational.runFrom_add,eu,Operational.runFrom_add,er]
  refine ⟨9+(sc+2),by omega,?_⟩
  rw [execution]
  refine ⟨frame,suffix_context_call k s r b p ctx frame,?_,?_⟩
  · by_cases accepted : matrixMagnitudeSafe p.R C <;>simp [r,suffixGuardDecoded,currentFlag,accepted]
  · intro addr ha
    exact (congrFun gmem addr).trans (same addr ha)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
