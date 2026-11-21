module
public import Schur.BFSLevelSuffixLeftBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_basis_guard_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b M : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (layout : SuffixLayout p) (hb : 2≤b) (hStore : StorageInvariant s)
    (hpc : s.pc=controlLabel k 1114 (by decide)) (res : SuffixNaturalResources p M)
    (literal : NativeLiteralBound (levelProgram k) M) (hNat : ∀r,s.naturals r≤M) :
    ∃steps≤256*(p.n+1)^3,
      SuffixTotalReturn k s (runFrom (levelProgram k) A tape s steps) b p ∧
      (∀r,(runFrom (levelProgram k) A tape s steps).naturals r≤M) ∧
      (∀t,t≤steps → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M^(2^24)) := by
  let C:=MultiplyVM.memoryMatrix p.n p.newBasis s.memory
  obtain ⟨gc,hgc,gf,gctx,gpc,goutside,greset,gthrough⟩:=suffix_guard_bounded_stage k .basis A tape s b M p ctx hpc C rfl
    (layout.scratch .newBasis) res literal hNat
  let g:=runFrom (levelProgram k) A tape s gc
  by_cases good : matrixMagnitudeSafe p.R C
  · have gp : g.pc=controlLabel k 1124 (by decide):=by simpa only [good,ite_true,suffixGuardNext] using gpc
    let TA:=17*p.n*p.n+10
    let a:=runFrom (levelProgram k) A tape g TA
    have adj:=suffix_adjoint_bounded_stage k A tape g b M p gctx gp hb (runFrom_storageInvariant _ A tape s hStore gc)
      layout.adjoint (MultiplyVM.memoryMatrix p.n p.frame g.memory) rfl res literal greset
    have ac : SuffixContext k a b p:=adj.2.1
    have areset : ∀r,a.naturals r≤M:=adj.2.2.2.2.2.1
    have athrough:=adj.2.2.2.2.2.2
    let TM:=24*p.n^3+13*p.n^2+4*p.n+10
    let m:=runFrom (levelProgram k) A tape a TM
    have product:=suffix_multiply_bounded_stage k .left A tape a b M p ac adj.2.2.1
      (MultiplyVM.memoryMatrix p.n p.adjoint a.memory) (MultiplyVM.memoryMatrix p.n p.schur a.memory) rfl rfl
      (layout.disjoint .adjoint .left (by decide)) (layout.disjoint .schur .left (by decide)) res literal areset
    have mc : SuffixContext k m b p:=product.2.1
    have mreset : ∀r,m.naturals r≤M:=product.2.2.2.2.2.1
    have mthrough:=product.2.2.2.2.2.2
    obtain ⟨lc,hlc,result,lreset,lthrough⟩:=suffix_left_guard_natural_bounds k A tape m b M p mc layout product.2.2.1 res literal mreset
    have aTail:=prefix_naturals_append A tape a m TM lc (M^(2^24)) rfl mthrough lthrough
    have gTail:=prefix_naturals_append A tape g a TA (TM+lc) (M^(2^24)) rfl athrough aTail
    have full:=prefix_naturals_append A tape s g gc (TA+(TM+lc)) (M^(2^24)) rfl gthrough gTail
    have execution : runFrom (levelProgram k) A tape s (gc+(TA+(TM+lc)))=runFrom (levelProgram k) A tape m lc:=by
      rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
    refine ⟨gc+(TA+(TM+lc)),by dsimp [TA,TM];nlinarith,?_⟩
    rw [execution]
    refine ⟨?_,lreset,full⟩
    exact SuffixTotalReturn.prepend k s g _ b p gf
      (SuffixTotalReturn.prepend k g a _ b p adj.1
        (SuffixTotalReturn.prepend k a m _ b p product.1 result (fun addr ha=>product.2.2.2.2.1 addr ha.left))
        (fun addr ha=>adj.2.2.2.2.1 addr ha.adjoint))
      (fun addr ha=>goutside addr ha.scratch)
  · have gp : g.pc=controlLabel k 1198 (by decide):=by simpa only [good,ite_false] using gpc
    have finish : runFrom (levelProgram k) A tape g 1=exceptionFlagAfter k g:=
      exceptionFlag_steps k A tape g gp gctx.status gctx.zero gctx.one gctx.two
    have full:=prefix_naturals_append A tape s g gc 1 (M^(2^24)) rfl gthrough
      (fun t ht j=>suffix_control_prefix_naturals k A tape g M res.two literal greset t (by omega) j)
    refine ⟨gc+1,by nlinarith,?_⟩
    rw [Operational.runFrom_add,finish]
    exact ⟨SuffixTotalReturn.prepend k s g _ b p gf (suffix_exception_return k g b p gctx)
      (fun addr ha=>goutside addr ha.scratch),suffix_exception_natural_reset k g M (by have h:=res.two;omega) greset,full⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
