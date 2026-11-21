module
public import Schur.BFSNonScalarParentRefinement
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- Compact block extraction is a deterministic prefix. It does not depend on
the numerical child, the rank probe or any future Gaussian packet. -/
theorem boundary_loaded_prefix {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (C : Matrix (Fin node.order) (Fin node.order) ℂ)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (rep : SweepMemory s.memory d.buffers S Q old frames (node::rest) offset)
    (layout : SweepStaticLayout d) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 16 (by decide))
    (hStart : s.naturals 3=offset) (hStop : s.naturals 40=offset+node.order)
    (hflag : s.naturals 42=0) (hnonscalar : node.order≠1)
    (hExtract : extractBlockValue S offset node.order=some C) :
    let T := (20*node.order+4)*node.order+22
    let e := runFrom actualLevelProgram A tape s T
    e.pc=controlLabel actualLocalSplitKernel 41 (by decide) ∧
      SweepContext actualLocalSplitKernel e p d horizontal ∧
      SweepMemory e.memory d.buffers S Q old frames (node::rest) offset ∧
      e.naturals 3=offset ∧ e.naturals 4=offset+node.order ∧ e.naturals 5=node.order ∧
      factorMemoryMatrix node.order e.memory (e.naturals 14)=C ∧
      e.usedBits=s.usedBits ∧ e.naturals 7=s.naturals 7 ∧ e.naturals 8=s.naturals 8 ∧
      StorageInvariant e ∧ SweepControlFrame actualLocalSplitKernel s e := by
  obtain ⟨_,hEnd⟩ := SweepMemory.next_positive s.memory d.buffers S Q old frames node rest offset rep
  have hmn : node.order ≤ d.n := by omega
  have Cref : C=S.submatrix (blockEmbedding d.n offset node.order hEnd) (blockEmbedding d.n offset node.order hEnd) :=
    Option.some.inj (hExtract.symm.trans (extractBlockValue_eq S offset node.order hEnd))
  subst C
  let T := (20*node.order+4)*node.order+22
  let e := runFrom actualLevelProgram A tape s T
  obtain ⟨epc,es,ep,eb,estart,estop,eorder,eC,en,er,ec,eOutside⟩ :=
    nonscalar_extracted_value actualLocalSplitKernel A tape s node.order offset S hEnd hpc ctx.status
      ctx.order hStart hStop hnonscalar hflag ctx.zero ctx.one ctx.two
      (by rw [ctx.schur];exact rep.schur)
      (by simpa only [ctx.schur,ctx.compact] using layout.extract_separated d node.order offset hEnd)
  have control : SweepControlFrame actualLocalSplitKernel s e := by
    refine ⟨es,ep,?_,?_⟩
    · intro r hr
      apply en r (by dsimp only [FixedSweepNatural] at hr;omega)
      · intro heq;have hv:=congrArg Fin.val heq;change r.val=4 at hv
        dsimp only [FixedSweepNatural] at hr;omega
      · intro heq;have hv:=congrArg Fin.val heq;change r.val=5 at hv
        dsimp only [FixedSweepNatural] at hr;omega
      · intro heq;have hv:=congrArg Fin.val heq;change r.val=24 at hv
        dsimp only [FixedSweepNatural] at hr;omega
    · intro r hr
      apply er r
      left
      dsimp only [FixedSweepReal] at hr
      omega
  have nextContext := SweepContext.control_frame actualLocalSplitKernel s e p d horizontal ctx control
  have nextRep : SweepMemory e.memory d.buffers S Q old frames (node::rest) offset := by
    apply compact_sweep_memory_frame s.memory e.memory d.buffers S Q old frames (node::rest)
      offset node.order d.compact d.localBasis d.workspace d.scratch rep layout.kernel hmn
    change ∀a,a<s.naturals 14 ∨ s.naturals 14+2*node.order*node.order ≤ a →
      e.memory a=s.memory a at eOutside
    rw [ctx.compact] at eOutside
    exact eOutside
  have stable (j : ℕ) (hj : j<32) (h4 : j≠4) (h5 : j≠5) (h24 : j≠24) :
      e.naturals ⟨j,by change j<256;omega⟩=s.naturals ⟨j,by change j<256;omega⟩ := by
    apply en _ (Or.inl hj)
    · intro heq;have hv:=congrArg Fin.val heq;change j=4 at hv;omega
    · intro heq;have hv:=congrArg Fin.val heq;change j=5 at hv;omega
    · intro heq;have hv:=congrArg Fin.val heq;change j=24 at hv;omega
  have target : e.naturals 14=s.naturals 14 := stable 14 (by decide) (by decide) (by decide) (by decide)
  refine ⟨epc,nextContext,nextRep,estart,estop,eorder,?_,eb,
    stable 7 (by decide) (by decide) (by decide) (by decide),
    stable 8 (by decide) (by decide) (by decide) (by decide),
    runFrom_storageInvariant actualLevelProgram A tape s storage T,control⟩
  rw [target]
  exact eC

end SchurFormal.BFSLevelVM
