module
public import Schur.BFSLevelSuffixTotalFrame
public import Schur.BFSLevelSuffixValueModel
public import Schur.QRStorageFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false

structure SuffixValueReturn (k : LocalSplitKernel)
    (initial current : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData)
    (Q S : Matrix (Fin p.n) (Fin p.n) ℂ) extends SuffixTotalReturn k initial current b p : Prop where
  success : current.naturals 23=0
  schurPointer : current.naturals 9=p.raw
  rawPointer : current.naturals 53=p.schur
  basisPointer : current.naturals 54=p.newBasis
  newBasisPointer : current.naturals 55=p.basis
  schurValue : MultiplyVM.memoryMatrix p.n p.raw current.memory=S
  basisValue : MultiplyVM.memoryMatrix p.n p.newBasis current.memory=Q
  storage : StorageInvariant current

theorem SuffixValueReturn.prepend (k : LocalSplitKernel) (s t u : MachineState (levelProgram k))
    (b : ℕ) (p : SuffixData) (Q S : Matrix (Fin p.n) (Fin p.n) ℂ)
    (f : SuffixCallFrame k s t) (h : SuffixValueReturn k t u b p Q S)
    (hm : ∀addr,SuffixOutside p addr → t.memory addr=s.memory addr) : SuffixValueReturn k s u b p Q S :=
  ⟨SuffixTotalReturn.prepend k s t u b p f h.toSuffixTotalReturn hm,h.success,h.schurPointer,h.rawPointer,
    h.basisPointer,h.newBasisPointer,h.schurValue,h.basisValue,h.storage⟩

end SchurFormal.BFSLevelVM
