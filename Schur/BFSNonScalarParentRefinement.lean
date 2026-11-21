module
public import Schur.BFSLoadedParentRefinement
public import Schur.BFSLevelExtractedValue
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

/-- Complete non-scalar source-head refinement, beginning at the actual old
boundary decoder and ending at the next parent-loop test. -/
theorem nonscalar_parent_refines {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (head : FrameData×ℕ×ℕ)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (rep : SweepMemory s.memory d.buffers S Q old frames (node::rest) offset)
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 16 (by decide))
    (hStart : s.naturals 3=offset) (hStop : s.naturals 40=offset+node.order)
    (hflag : s.naturals 42=0) (hnonscalar : node.order≠1)
    (hused : s.naturals 7 ≤ p.entryCap)
    (hcap : ∀ r, r ≤ node.order → s.naturals 7+node.order*r ≤ p.entryCap →
      s.usedBits+2*p.wordWidth*(node.order*r) ≤ cap)
    (hRound :
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hSome : processHead tape p horizontal S node offset s.usedBits (s.naturals 7)=some head) :
    ∃ T, T ≤ numericalParentWork p node.order+48*node.order*node.order+13*node.order+220 ∧
      let f := runFrom actualLevelProgram A tape s T
      f.pc=controlLabel actualLocalSplitKernel 12 (by decide) ∧ f.status=.running ∧
      f.usedBits=head.2.1 ∧ f.naturals 3=offset+node.order ∧ f.naturals 7=head.2.2 ∧
      f.naturals 8=s.naturals 8+head.1.children.length-1 ∧
      SweepContext actualLocalSplitKernel f p d horizontal ∧
      SweepMemory f.memory d.buffers S Q old (frames++[head.1]) rest (offset+node.order) ∧
      StorageInvariant f ∧ SweepControlFrame actualLocalSplitKernel s f := by
  obtain ⟨hPos,hEnd⟩ := SweepMemory.next_positive s.memory d.buffers S Q old frames node rest offset rep
  have hmn : node.order ≤ d.n := by omega
  let C := S.submatrix (blockEmbedding d.n offset node.order hEnd) (blockEmbedding d.n offset node.order hEnd)
  have hExtract : extractBlockValue S offset node.order=some C := extractBlockValue_eq S offset node.order hEnd
  have h0 : node.order≠0 := by omega
  simp only [processHead,if_neg h0,if_neg hnonscalar,hExtract,Option.bind_some] at hSome
  obtain ⟨out,hLocal,hHead⟩ : ∃ out : LocalSplitResult node.order,
      localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
        p.magnitude horizontal (node.cell.midpoint horizontal) C s.usedBits (s.naturals 7)=some out ∧
      head=(⟨offset,node,out.basis,splitChildren node horizontal out.rank⟩,out.nextBit,out.nextEntry) := by
    cases hh : localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
        p.magnitude horizontal (node.cell.midpoint horizontal) C s.usedBits (s.naturals 7) with
    | none => simp [hh] at hSome
    | some out =>
      simp [hh] at hSome
      exact ⟨out,rfl,hSome.symm⟩
  subst head
  let T₁ := (20*node.order+4)*node.order+22
  let e := runFrom actualLevelProgram A tape s T₁
  obtain ⟨epc,es,ep,eb,estart,estop,eorder,eC,en,er,ec,eOutside⟩ :=
    nonscalar_extracted_value actualLocalSplitKernel A tape s node.order offset S hEnd hpc ctx.status
      ctx.order hStart hStop hnonscalar hflag ctx.zero ctx.one ctx.two
      (by rw [ctx.schur];exact rep.schur)
      (by simpa only [ctx.schur,ctx.compact] using layout.extract_separated d node.order offset hEnd)
  change e.usedBits=s.usedBits at eb
  have eControl : SweepControlFrame actualLocalSplitKernel s e := by
    refine ⟨es,ep,?_,?_⟩
    · intro r hr
      have hb : r.val<32 ∨ 52 ≤ r.val := by dsimp only [FixedSweepNatural] at hr;omega
      apply en r hb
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
  have eContext := SweepContext.control_frame actualLocalSplitKernel s e p d horizontal ctx eControl
  have eRep : SweepMemory e.memory d.buffers S Q old frames (node::rest) offset := by
    apply compact_sweep_memory_frame s.memory e.memory d.buffers S Q old frames (node::rest)
      offset node.order d.compact d.localBasis d.workspace d.scratch rep layout.kernel hmn
    change ∀ a, a<s.naturals 14 ∨ s.naturals 14+2*node.order*node.order ≤ a →
      e.memory a=s.memory a at eOutside
    rw [ctx.compact] at eOutside
    exact eOutside
  have stable (j : ℕ) (hj : j<32) (h4 : j≠4) (h5 : j≠5) (h24 : j≠24) :
      e.naturals ⟨j,by change j<256;omega⟩=s.naturals ⟨j,by change j<256;omega⟩ := by
    apply en _ (Or.inl hj)
    · intro heq;have hv:=congrArg Fin.val heq;change j=4 at hv;omega
    · intro heq;have hv:=congrArg Fin.val heq;change j=5 at hv;omega
    · intro heq;have hv:=congrArg Fin.val heq;change j=24 at hv;omega
  have eUsed : e.naturals 7=s.naturals 7 := stable 7 (by decide) (by decide) (by decide) (by decide)
  have eCount : e.naturals 8=s.naturals 8 := stable 8 (by decide) (by decide) (by decide) (by decide)
  have eTarget : e.naturals 14=s.naturals 14 := stable 14 (by decide) (by decide) (by decide) (by decide)
  have eCValue : factorMemoryMatrix node.order e.memory (e.naturals 14)=C := by
    rw [eTarget]
    exact eC
  have eStorage := runFrom_storageInvariant actualLevelProgram A tape s storage T₁
  have eLocal : localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
      p.magnitude horizontal (node.cell.midpoint horizontal) C e.usedBits (e.naturals 7)=some out := by
    rw [eb,eUsed]
    exact hLocal
  obtain ⟨T₂,hT₂,fpc,fs,fbits,fstart,fused,fcount,fctx,frep,fstore,fframe⟩ :=
    loaded_parent_refines A tape e p d horizontal S Q old frames node rest offset C out
      eContext eRep layout numeric eStorage epc estart estop eorder eCValue
      (by rw [eUsed];exact hused)
      (by simpa only [eb,eUsed] using hcap) hRound eLocal
  let f := runFrom actualLevelProgram A tape e T₂
  have execution : runFrom actualLevelProgram A tape s (T₁+T₂)=f := Operational.runFrom_add A tape s T₁ T₂
  refine ⟨T₁+T₂,?_,?_⟩
  · calc
      T₁+T₂ ≤ ((20*node.order+4)*node.order+22)+
        (numericalParentWork p node.order+28*node.order*node.order+9*node.order+198) :=
          Nat.add_le_add le_rfl hT₂
      _ = numericalParentWork p node.order+48*node.order*node.order+13*node.order+220 := by ring
  · rw [execution]
    refine ⟨fpc,fs,fbits,fstart,fused,?_,fctx,frep,fstore,?_⟩
    · change f.naturals 8=e.naturals 8+(splitChildren node horizontal out.rank).length-1 at fcount
      rw [eCount] at fcount
      exact fcount
    · exact SweepControlFrame.trans actualLocalSplitKernel s e f eControl fframe

end SchurFormal.BFSLevelVM
