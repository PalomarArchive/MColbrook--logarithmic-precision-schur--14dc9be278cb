module
public import Schur.BFSLevelSuffixBasisTotal
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_entry_total {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (ctx : SuffixContext k s b p) (layout : SuffixLayout p) (hb : 2≤b) (hStore : StorageInvariant s)
    (hpc : s.pc=controlLabel k 1100 (by decide)) :
    ∃steps≤512*(p.n+1)^3,
      SuffixTotalReturn k s (runFrom (levelProgram k) A tape s steps) b p := by
  let C:=MultiplyVM.memoryMatrix p.n p.frame s.memory
  obtain ⟨gc,hgc,gf,gctx,gpc,goutside⟩:=suffix_guard_stage k .frame A tape s b p ctx hpc C rfl (layout.scratch .frame)
  let g:=runFrom (levelProgram k) A tape s gc
  by_cases good : matrixMagnitudeSafe p.R C
  · have gp : g.pc=controlLabel k 1110 (by decide):=by simpa only [good,ite_true,suffixGuardNext] using gpc
    let T:=24*p.n^3+13*p.n^2+4*p.n+10
    let m:=runFrom (levelProgram k) A tape g T
    have product:=suffix_multiply_stage k .basis A tape g b p gctx gp
      (MultiplyVM.memoryMatrix p.n p.basis g.memory) (MultiplyVM.memoryMatrix p.n p.frame g.memory) rfl rfl
      (layout.disjoint .basis .newBasis (by decide)) (layout.disjoint .frame .newBasis (by decide))
    have mc : SuffixContext k m b p:=product.2.1
    have gs : StorageInvariant g:=runFrom_storageInvariant _ A tape s hStore gc
    have ms : StorageInvariant m:=runFrom_storageInvariant _ A tape g gs T
    obtain ⟨bc,hbc,result⟩:=suffix_basis_guard_total k A tape m b p mc layout hb ms product.2.2.1
    refine ⟨gc+(T+bc),by dsimp [T];nlinarith,?_⟩
    rw [Operational.runFrom_add,Operational.runFrom_add]
    exact SuffixTotalReturn.prepend k s g _ b p gf
      (SuffixTotalReturn.prepend k g m _ b p product.1 result (fun addr ha=>product.2.2.2.2 addr ha.basis))
      (fun addr ha=>goutside addr ha.scratch)
  · have gp : g.pc=controlLabel k 1198 (by decide):=by simpa only [good,ite_false] using gpc
    have finish : runFrom (levelProgram k) A tape g 1=exceptionFlagAfter k g:=
      exceptionFlag_steps k A tape g gp gctx.status gctx.zero gctx.one gctx.two
    refine ⟨gc+1,by nlinarith,?_⟩
    rw [Operational.runFrom_add,finish]
    exact SuffixTotalReturn.prepend k s g _ b p gf (suffix_exception_return k g b p gctx)
      (fun addr ha=>goutside addr ha.scratch)

end SchurFormal.BFSLevelVM
