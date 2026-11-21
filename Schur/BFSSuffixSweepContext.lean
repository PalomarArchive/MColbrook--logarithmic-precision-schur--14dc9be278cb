module
public import Schur.BFSSweepContext
public import Schur.BFSLevelSuffixValueResult
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def SweepData.swapOutputs (d : SweepData) : SweepData :=
  {d with
    toSuffixData := {d.toSuffixData with
      schur := d.raw
      raw := d.schur
      basis := d.newBasis
      newBasis := d.basis}}

/-- The successful suffix changes exactly the live Schur and basis pointers.
All controls for the next old-parent sweep remain available. -/
theorem suffix_value_sweep_context (k : LocalSplitKernel)
    (s t : MachineState (levelProgram k)) (p : Controls) (d : SweepData) (horizontal : Bool)
    (Q S : Matrix (Fin d.n) (Fin d.n) ℂ)
    (ctx : SweepContext k s p d horizontal)
    (ret : SuffixValueReturn k s t p.b d.toSuffixData Q S) :
    SweepContext k t p d.swapOutputs horizontal := by
  have ns (i : ℕ) (hi : i<256) (hs : SuffixStableNative i) :
      t.naturals ⟨i,hi⟩=s.naturals ⟨i,hi⟩ :=
    ret.naturals ⟨i,hi⟩ hs
  have n0 := ns 0 (by decide) (by norm_num [SuffixStableNative])
  have n10 := ns 10 (by decide) (by norm_num [SuffixStableNative])
  have n11 := ns 11 (by decide) (by norm_num [SuffixStableNative])
  have n26 := ns 26 (by decide) (by norm_num [SuffixStableNative])
  have n52 := ns 52 (by decide) (by norm_num [SuffixStableNative])
  have n56 := ns 56 (by decide) (by norm_num [SuffixStableNative])
  have n29 := ns 29 (by decide) (by norm_num [SuffixStableNative])
  have n30 := ns 30 (by decide) (by norm_num [SuffixStableNative])
  have n31 := ns 31 (by decide) (by norm_num [SuffixStableNative])
  have rr (i : ℕ) (hi : i<16) :
      realValue (t.reals ⟨i,by change i<224;omega⟩)=realValue (s.reals ⟨i,by change i<224;omega⟩) :=
    congrArg realValue (ret.reals _ (Or.inl hi))
  have r14 := rr 14 (by decide)
  have r10 := rr 10 (by decide)
  have suffix : SuffixContext k t p.b d.swapOutputs.toSuffixData :=
    ⟨ret.status,ret.precision,n0.trans ctx.order,ret.schurPointer,n10.trans ctx.frame,
      n11.trans ctx.markers,n26.trans ctx.scratch,n52.trans ctx.left,ret.rawPointer,
      ret.basisPointer,ret.newBasisPointer,n56.trans ctx.adjoint,n30.trans ctx.zero,
      n31.trans ctx.one,n29.trans ctx.two,ret.success,r14.trans ctx.lower,r10.trans ctx.upper⟩
  refine ⟨suffix,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ctx.magnitude⟩
  · exact (ns 12 (by decide) (by norm_num [SuffixStableNative])).trans ctx.snapshot
  · exact (ns 13 (by decide) (by norm_num [SuffixStableNative])).trans ctx.cells
  · exact (ns 14 (by decide) (by norm_num [SuffixStableNative])).trans ctx.compact
  · exact (ns 15 (by decide) (by norm_num [SuffixStableNative])).trans ctx.localBasis
  · exact (ns 16 (by decide) (by norm_num [SuffixStableNative])).trans ctx.workspace
  · exact (ns 17 (by decide) (by norm_num [SuffixStableNative])).trans ctx.entryCap
  · exact (ns 18 (by decide) (by norm_num [SuffixStableNative])).trans ctx.count
  · exact (ns 19 (by decide) (by norm_num [SuffixStableNative])).trans ctx.width
  · exact (ns 20 (by decide) (by norm_num [SuffixStableNative])).trans ctx.terms
  · exact (ns 21 (by decide) (by norm_num [SuffixStableNative])).trans ctx.ell
  · exact (ns 22 (by decide) (by norm_num [SuffixStableNative])).trans ctx.horizontal
  · exact (rr 4 (by decide)).trans ctx.realTwo
  · exact (rr 8 (by decide)).trans ctx.realZero
  · exact (rr 9 (by decide)).trans ctx.realOne
  · exact (rr 11 (by decide)).trans ctx.logTwo
  · exact (rr 12 (by decide)).trans ctx.pi

end SchurFormal.BFSLevelVM
