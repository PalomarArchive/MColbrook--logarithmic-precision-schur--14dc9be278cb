module
public import Schur.BFSProcessHead
public import Schur.LocalSplitCounters
public section
namespace SchurFormal.SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem processHead_some_bit_entry_relation {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (node : BlockNode) (offset bits used gridBits : ℕ) (head : FrameData×ℕ×ℕ)
    (hused : used ≤ p.entryCap) (hbits : bits=2*p.wordWidth*used+gridBits)
    (h : processHead tape p horizontal S node offset bits used=some head) :
    head.2.1=2*p.wordWidth*head.2.2+gridBits ∧ head.2.2 ≤ p.entryCap := by
  by_cases h0 : node.order=0
  · simp [processHead,h0] at h
  by_cases h1 : node.order=1
  · have he : head=(⟨offset,node,1,[node]⟩,bits,used) := by
      simpa [processHead,h0,h1] using h.symm
    subst head
    exact ⟨hbits,hused⟩
  cases hC : extractBlockValue S offset node.order with
  | none => simp [processHead,h0,h1,hC] at h
  | some C =>
    cases hLocal : localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth
        p.entryCap p.magnitude horizontal (node.cell.midpoint horizontal) C bits used with
    | none => simp [processHead,h0,h1,hC,hLocal] at h
    | some result =>
      have he : head=(⟨offset,node,result.basis,splitChildren node horizontal result.rank⟩,
          result.nextBit,result.nextEntry) := by
        simpa [processHead,h0,h1,hC,hLocal] using h.symm
      subst head
      exact localSplitValue_some_bit_entry_relation tape p.b p.newtonCount p.seriesCount p.ell
        p.wordWidth p.entryCap gridBits p.magnitude horizontal (node.cell.midpoint horizontal)
        C bits used result hused hbits hLocal

end SchurFormal.SubdivisionValue
