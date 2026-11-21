module
public import Schur.SpectralHalfLabels
public import Schur.LocalSplitValue
public section
namespace SchurFormal.SubdivisionValue
open BlockCompression SpectralHalfLabels
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def prefixBlockIndex (r s : ℕ) (i : Fin (r+s)) : ℕ :=
  if i.val < r then 0 else 1

@[expose] noncomputable def prefixFiberEquiv (r s : ℕ) :
    {i : Fin (r+s) // prefixBlockIndex r s i=0} ≃ Fin r where
  toFun i := ⟨i.val.val,by
    by_contra h
    have he := i.property
    simp [prefixBlockIndex,h] at he⟩
  invFun j := ⟨Fin.castAdd s j,by simp [prefixBlockIndex]⟩
  left_inv i := by apply Subtype.ext; apply Fin.ext; rfl
  right_inv j := rfl

@[expose] noncomputable def suffixFiberEquiv (r s : ℕ) :
    {i : Fin (r+s) // prefixBlockIndex r s i=1} ≃ Fin s where
  toFun i := ⟨i.val.val-r,by
    have hi := i.val.isLt
    have hh : ¬i.val.val < r := by
      intro h
      have he := i.property
      simp [prefixBlockIndex,h] at he
    omega⟩
  invFun j := ⟨Fin.natAdd r j,by
    simp [prefixBlockIndex]⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hh : ¬i.val.val < r := by
      intro h
      have he := i.property
      simp [prefixBlockIndex,h] at he
    change r+(i.val.val-r)=i.val.val
    omega
  right_inv j := by apply Fin.ext; simp

theorem prefixFiberIndex (r s : ℕ) (j : Fin r) :
    blockIndexEmbedding (prefixFiberEquiv r s) j=Fin.castAdd s j := rfl

theorem suffixFiberIndex (r s : ℕ) (j : Fin s) :
    blockIndexEmbedding (suffixFiberEquiv r s) j=Fin.natAdd r j := rfl

theorem lowerLeftMask_blockTriangular (r s : ℕ)
    (C : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)
    (hz : RangeAlignment.lowerLeftMask (fun i => decide (i.val < r)) C=0) :
    C.BlockTriangular (prefixBlockIndex r s) := by
  intro i j hij
  by_cases hi : i.val < r
  · simp [prefixBlockIndex,hi] at hij
  by_cases hj : j.val < r
  · have he := congrArg (fun T : Matrix (Fin (r+s)) (Fin (r+s)) ℂ => T i j) hz
    simpa [RangeAlignment.lowerLeftMask,entryMask,hi,hj] using he
  · simp [prefixBlockIndex,hi,hj] at hij

theorem prefixFiber_selected (r s : ℕ) (j : Fin r) :
    decide ((blockIndexEmbedding (prefixFiberEquiv r s) j).val < r)=true := by
  simp [prefixFiberIndex]

theorem suffixFiber_unselected (r s : ℕ) (j : Fin s) :
    decide ((blockIndexEmbedding (suffixFiberEquiv r s) j).val < r)=false := by
  simp [suffixFiberIndex]

theorem prefix_reindexedBlock (r s : ℕ) (C : Matrix (Fin (r+s)) (Fin (r+s)) ℂ) :
    reindexedBlock (prefixBlockIndex r s) 0 (prefixFiberEquiv r s) C=
      C.submatrix (Fin.castAdd s) (Fin.castAdd s) := rfl

theorem suffix_reindexedBlock (r s : ℕ) (C : Matrix (Fin (r+s)) (Fin (r+s)) ℂ) :
    reindexedBlock (prefixBlockIndex r s) 1 (suffixFiberEquiv r s) C=
      C.submatrix (Fin.natAdd r) (Fin.natAdd r) := rfl
end SchurFormal.SubdivisionValue
