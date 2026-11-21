module
public import Schur.BFSLevelSuffixRawBounds
public import Schur.BFSLevelSuffixMultiplyStageBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_left_guard_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b M : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (layout : SuffixLayout p)
    (hpc : s.pc=controlLabel k 1131 (by decide)) (res : SuffixNaturalResources p M)
    (literal : NativeLiteralBound (levelProgram k) M) (hNat : ∀r,s.naturals r≤M) :
    ∃steps≤128*(p.n+1)^3,
      SuffixTotalReturn k s (runFrom (levelProgram k) A tape s steps) b p ∧
      (∀r,(runFrom (levelProgram k) A tape s steps).naturals r≤M) ∧
      (∀t,t≤steps → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M^(2^24)) := by
  let C:=MultiplyVM.memoryMatrix p.n p.left s.memory
  obtain ⟨gc,hgc,gf,gctx,gpc,goutside,greset,gthrough⟩:=suffix_guard_bounded_stage k .left A tape s b M p ctx hpc C rfl
    (layout.scratch .left) res literal hNat
  let g:=runFrom (levelProgram k) A tape s gc
  by_cases good : matrixMagnitudeSafe p.R C
  · have gp : g.pc=controlLabel k 1141 (by decide):=by simpa only [good,ite_true,suffixGuardNext] using gpc
    let T:=24*p.n^3+13*p.n^2+4*p.n+10
    let m:=runFrom (levelProgram k) A tape g T
    have product:=suffix_multiply_bounded_stage k .raw A tape g b M p gctx gp
      (MultiplyVM.memoryMatrix p.n p.left g.memory) (MultiplyVM.memoryMatrix p.n p.frame g.memory) rfl rfl
      (layout.disjoint .left .raw (by decide)) (layout.disjoint .frame .raw (by decide)) res literal greset
    have mc : SuffixContext k m b p:=product.2.1
    have mreset : ∀r,m.naturals r≤M:=product.2.2.2.2.2.1
    have mthrough:=product.2.2.2.2.2.2
    obtain ⟨rc,hrc,result,rreset,rthrough⟩:=suffix_raw_guard_natural_bounds k A tape m b M p mc layout product.2.2.1 res literal mreset
    have gTail:=prefix_naturals_append A tape g m T rc (M^(2^24)) rfl mthrough rthrough
    have full:=prefix_naturals_append A tape s g gc (T+rc) (M^(2^24)) rfl gthrough gTail
    have execution : runFrom (levelProgram k) A tape s (gc+(T+rc))=runFrom (levelProgram k) A tape m rc:=by
      rw [Operational.runFrom_add,Operational.runFrom_add]
    refine ⟨gc+(T+rc),by dsimp [T];nlinarith,?_⟩
    rw [execution]
    refine ⟨?_,rreset,full⟩
    exact SuffixTotalReturn.prepend k s g _ b p gf
      (SuffixTotalReturn.prepend k g m _ b p product.1 result (fun a ha=>product.2.2.2.2.1 a ha.raw))
      (fun a ha=>goutside a ha.scratch)
  · have gp : g.pc=controlLabel k 1198 (by decide):=by simpa only [good,ite_false] using gpc
    have finish : runFrom (levelProgram k) A tape g 1=exceptionFlagAfter k g:=
      exceptionFlag_steps k A tape g gp gctx.status gctx.zero gctx.one gctx.two
    have full:=prefix_naturals_append A tape s g gc 1 (M^(2^24)) rfl gthrough
      (fun t ht j=>suffix_control_prefix_naturals k A tape g M res.two literal greset t (by omega) j)
    refine ⟨gc+1,by nlinarith,?_⟩
    rw [Operational.runFrom_add,finish]
    exact ⟨SuffixTotalReturn.prepend k s g _ b p gf (suffix_exception_return k g b p gctx)
      (fun a ha=>goutside a ha.scratch),suffix_exception_natural_reset k g M (by have h:=res.two;omega) greset,full⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
