module
public import Schur.BFSLevelSuffixBasisBounds
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_entry_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b M : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (layout : SuffixLayout p) (hb : 2≤b) (hStore : StorageInvariant s)
    (hpc : s.pc=controlLabel k 1100 (by decide)) (res : SuffixNaturalResources p M)
    (literal : NativeLiteralBound (levelProgram k) M) (hNat : ∀r,s.naturals r≤M) :
    ∃steps≤512*(p.n+1)^3,
      SuffixTotalReturn k s (runFrom (levelProgram k) A tape s steps) b p ∧
      (∀r,(runFrom (levelProgram k) A tape s steps).naturals r≤M) ∧
      (∀t,t≤steps → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M^(2^24)) := by
  let C:=MultiplyVM.memoryMatrix p.n p.frame s.memory
  obtain ⟨gc,hgc,gf,gctx,gpc,goutside,greset,gthrough⟩:=suffix_guard_bounded_stage k .frame A tape s b M p ctx hpc C rfl
    (layout.scratch .frame) res literal hNat
  let g:=runFrom (levelProgram k) A tape s gc
  by_cases good : matrixMagnitudeSafe p.R C
  · have gp : g.pc=controlLabel k 1110 (by decide):=by simpa only [good,ite_true,suffixGuardNext] using gpc
    let T:=24*p.n^3+13*p.n^2+4*p.n+10
    let m:=runFrom (levelProgram k) A tape g T
    have product:=suffix_multiply_bounded_stage k .basis A tape g b M p gctx gp
      (MultiplyVM.memoryMatrix p.n p.basis g.memory) (MultiplyVM.memoryMatrix p.n p.frame g.memory) rfl rfl
      (layout.disjoint .basis .newBasis (by decide)) (layout.disjoint .frame .newBasis (by decide)) res literal greset
    have mc : SuffixContext k m b p:=product.2.1
    have mreset : ∀r,m.naturals r≤M:=product.2.2.2.2.2.1
    have mthrough:=product.2.2.2.2.2.2
    have gs : StorageInvariant g:=runFrom_storageInvariant _ A tape s hStore gc
    have ms : StorageInvariant m:=runFrom_storageInvariant _ A tape g gs T
    obtain ⟨bc,hbc,result,breset,bthrough⟩:=suffix_basis_guard_natural_bounds k A tape m b M p mc layout hb ms product.2.2.1 res literal mreset
    have gTail:=prefix_naturals_append A tape g m T bc (M^(2^24)) rfl mthrough bthrough
    have full:=prefix_naturals_append A tape s g gc (T+bc) (M^(2^24)) rfl gthrough gTail
    have execution : runFrom (levelProgram k) A tape s (gc+(T+bc))=runFrom (levelProgram k) A tape m bc:=by
      rw [Operational.runFrom_add,Operational.runFrom_add]
    refine ⟨gc+(T+bc),by dsimp [T];nlinarith,?_⟩
    rw [execution]
    refine ⟨?_,breset,full⟩
    exact SuffixTotalReturn.prepend k s g _ b p gf
      (SuffixTotalReturn.prepend k g m _ b p product.1 result (fun addr ha=>product.2.2.2.2.1 addr ha.basis))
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

theorem suffix_all_naturals {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (steps M : ℕ)
    (hpc : (runFrom (levelProgram k) A tape s steps).pc=controlLabel k 1199 (by decide))
    (through : ∀t,t≤steps → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M) :
    ∀t,∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M :=
  runFrom_bound_of_active_return A tape s steps M (controlLabel k 1199 (by decide)) 30 (level_code_1199 k) hpc through

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
