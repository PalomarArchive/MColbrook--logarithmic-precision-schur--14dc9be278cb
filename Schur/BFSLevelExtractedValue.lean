module
public import Schur.BFSLevelExtraction
public import Schur.BFSProcessHead
public import Schur.QRFactorColumnMemory
public import Schur.MatrixMultiplyKernel
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue MultiplyVM CopyVM QRFactorVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- Actual non-scalar extraction loads precisely the diagonal block used by
the source value fold. The global source matrix is read from its stored bytes. -/
theorem nonscalar_extracted_value {inputOrder cap n : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : FairBitTape cap) (s : MachineState (levelProgram k)) (m offset : ℕ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hbound : offset+m ≤ n)
    (hpc : s.pc=controlLabel k 16 (by decide)) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hStart : s.naturals 3=offset)
    (hStop : s.naturals 40=offset+m) (hnonscalar : m≠1) (hflag : s.naturals 42=0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hS : memoryMatrix n (s.naturals 9) s.memory=S)
    (hCopy : Separated (FrameStorage.blockExtractConfig n m (s.naturals 9) (s.naturals 14) offset)) :
    let f := runFrom (levelProgram k) A tape s ((20*m+4)*m+22)
    f.pc=controlLabel k 41 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.naturals 3=offset ∧ f.naturals 4=offset+m ∧ f.naturals 5=m ∧
      factorMemoryMatrix m f.memory (s.naturals 14)=
        S.submatrix (blockEmbedding n offset m hbound) (blockEmbedding n offset m hbound) ∧
      (∀ r : Fin ((levelProgram k).extraNaturals+3), (r.val<32 ∨ 52 ≤ r.val) →
        r≠4 → r≠5 → r≠24 → f.naturals r=s.naturals r) ∧
      (∀ r : Fin (levelProgram k).realRegisters, r.val<16 ∨ 18 ≤ r.val → f.reals r=s.reals r) ∧
      CounterFrame k s f ∧
      ∀ a, a<s.naturals 14 ∨ s.naturals 14+2*m*m ≤ a → f.memory a=s.memory a := by
  let d := boundaryDecodeAfter k s
  have hSize : s.naturals 40-s.naturals 3=m := by omega
  have hDecode := boundary_decode_steps k A tape s hpc hs hz h1 hflag
  have dpc : d.pc=controlLabel k 30 (by decide) := by
    simp only [d,boundaryDecodeAfter,hSize,if_neg hnonscalar]
  have dM : d.naturals 5=m := by simpa [d,boundaryDecodeAfter,Fin.ext_iff] using hSize
  have dN : d.naturals 0=n := by simpa [d,boundaryDecodeAfter,Fin.ext_iff] using hn
  have dStart : d.naturals 3=offset := by simpa [d,boundaryDecodeAfter,Fin.ext_iff] using hStart
  have dS : d.naturals 9=s.naturals 9 := by simp [d,boundaryDecodeAfter,Fin.ext_iff]
  have dTarget : d.naturals 14=s.naturals 14 := by simp [d,boundaryDecodeAfter,Fin.ext_iff]
  have dZero : d.naturals 30=0 := by simpa [d,boundaryDecodeAfter,Fin.ext_iff] using hz
  have dOne : d.naturals 31=1 := by simpa [d,boundaryDecodeAfter,Fin.ext_iff] using h1
  have dTwo : d.naturals 29=2 := by simpa [d,boundaryDecodeAfter,Fin.ext_iff] using h2
  obtain ⟨fpc,fs,fm,fp,fb,fn,fr,counters⟩ :=
    extraction_to_cells_data k A tape d dpc hs dZero dOne dTwo
  let f := runFrom (levelProgram k) A tape d ((20*m+4)*m+18)
  let u := projectState (copyEmbedding k).toRegisterEmbedding 0 (extractSetupAfter k d)
  let c := FrameStorage.blockExtractConfig n m (s.naturals 9) (s.naturals 14) offset
  have fMemory : f.memory=(copyAfter u c).memory := by
    simpa only [dM,dN,dStart,dS,dTarget] using fm
  have uMemory : u.memory=s.memory := rfl
  have execution : runFrom (levelProgram k) A tape s ((20*m+4)*m+22)=f := by
    have ht : (20*m+4)*m+22=4+((20*m+4)*m+18) := by omega
    rw [ht,Operational.runFrom_add,hDecode]
  rw [execution]
  have dPrecision : d.precision=s.precision := rfl
  have dBits : d.usedBits=s.usedBits := rfl
  have low (r : Fin ((levelProgram k).extraNaturals+3)) (hr : r.val<32 ∨ 52 ≤ r.val)
      (h24 : r≠24) : f.naturals r=d.naturals r := by
    simpa only [dM] using fn r hr h24
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [dM] using fpc
  · simpa only [dM] using fs
  · simpa only [dM,dPrecision] using fp
  · simpa only [dM,dBits] using fb
  · exact (low 3 (Or.inl (by change 3<32;decide)) (by intro heq;have hv:=congrArg Fin.val heq;change (3:ℕ)=24 at hv;omega)).trans dStart
  · have h := low 4 (Or.inl (by change 4<32;decide)) (by intro heq;have hv:=congrArg Fin.val heq;change (4:ℕ)=24 at hv;omega)
    simpa [d,boundaryDecodeAfter,hStop,Fin.ext_iff] using h
  · exact (low 5 (Or.inl (by change 5<32;decide)) (by intro heq;have hv:=congrArg Fin.val heq;change (5:ℕ)=24 at hv;omega)).trans dM
  · rw [fMemory]
    funext i j
    have he := FrameStorage.copyAfter_extracted_block u n m (s.naturals 9) (s.naturals 14)
      offset i.val j.val i.isLt j.isLt hCopy
    change memoryComplex (copyAfter u c).memory (s.naturals 14) m i.val j.val=_
    rw [he,uMemory]
    exact congrFun (congrFun hS (blockEmbedding n offset m hbound i))
      (blockEmbedding n offset m hbound j)
  · intro r hr h4 h5 h24
    exact (low r hr h24).trans (by simp [d,boundaryDecodeAfter,Function.update_apply,h4,h5])
  · intro r hr
    simpa only [dM] using (fr r hr).trans (show d.reals r=s.reals r from rfl)
  · apply CounterFrame_trans k s d f (boundaryDecode_counter_frame k s)
    simpa only [dM] using counters

  · intro a ha
    rw [fMemory]
    have hout : (copyAfter u c).memory a=u.memory a := by
      apply copyAfter_memory_outside_all
      intro i hi j hj e
      change i<m at hi
      change j<m at hj
      have haddr := address_bounds (base:=s.naturals 14) hi hj
      have he := e.isLt
      simp only [c,targetAddress,FrameStorage.blockExtractConfig]
      change a≠address (s.naturals 14) m (0+i) (0+j)+e.val
      simp only [Nat.zero_add]
      omega
    exact hout.trans (congrFun uMemory a)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
