module
public import Schur.SubdivisionAlgorithm
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

/-- The first parent's value computation, factored from the unchanged source fold. -/
@[expose] noncomputable def processHead {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (node : BlockNode) (offset start used : ℕ) : Option (FrameData×ℕ×ℕ) :=
  if node.order=0 then none else
  if node.order=1 then some (⟨offset,node,1,[node]⟩,start,used) else do
    let C ← extractBlockValue S offset node.order
    let result ← localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
      p.magnitude horizontal (node.cell.midpoint horizontal) C start used
    some (⟨offset,node,result.basis,splitChildren node horizontal result.rank⟩,result.nextBit,result.nextEntry)

theorem processBlocks_cons_head {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (node : BlockNode) (rest : List BlockNode) (offset start used : ℕ) :
    processBlocks tape p horizontal S (node::rest) offset start used = (do
      let head ← processHead tape p horizontal S node offset start used
      let tail ← processBlocks tape p horizontal S rest (offset+node.order) head.2.1 head.2.2
      some (head.1::tail.1,tail.2.1,tail.2.2)) := by
  by_cases h0 : node.order=0
  · simp [processBlocks,processHead,h0]
  by_cases h1 : node.order=1
  · simp [processBlocks,processHead,h0,h1]
  cases hc : extractBlockValue S offset node.order with
  | none => simp [processBlocks,processHead,h0,h1,hc]
  | some C =>
    cases hr : localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
      p.magnitude horizontal (node.cell.midpoint horizontal) C start used with
    | none => simp [processBlocks,processHead,h0,h1,hc,hr]
    | some result => simp [processBlocks,processHead,h0,h1,hc,hr]

theorem processBlocks_some_head {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (node : BlockNode) (rest : List BlockNode) (offset start used : ℕ)
    (result : List FrameData×ℕ×ℕ)
    (h : processBlocks tape p horizontal S (node::rest) offset start used=some result) :
    ∃head tail,processHead tape p horizontal S node offset start used=some head ∧
      processBlocks tape p horizontal S rest (offset+node.order) head.2.1 head.2.2=some tail ∧
      result=(head.1::tail.1,tail.2.1,tail.2.2) := by
  rw [processBlocks_cons_head] at h
  cases hh : processHead tape p horizontal S node offset start used with
  | none => simp [hh] at h
  | some head =>
    cases ht : processBlocks tape p horizontal S rest (offset+node.order) head.2.1 head.2.2 with
    | none => simp [hh,ht] at h
    | some tail =>
      refine ⟨head,tail,rfl,ht,?_⟩
      simpa [hh,ht] using h.symm

theorem processHead_some_parent {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (node : BlockNode) (offset start used : ℕ) (result : FrameData×ℕ×ℕ)
    (h : processHead tape p horizontal S node offset start used=some result) :
    result.1.start=offset ∧ result.1.oldNode=node := by
  by_cases h0 : node.order=0
  · simp [processHead,h0] at h
  by_cases h1 : node.order=1
  · have he : result=(⟨offset,node,1,[node]⟩,start,used) := by simpa [processHead,h0,h1] using h.symm
    subst result
    exact ⟨rfl,rfl⟩
  cases hc : extractBlockValue S offset node.order with
  | none => simp [processHead,h0,h1,hc] at h
  | some C =>
    cases hr : localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
      p.magnitude horizontal (node.cell.midpoint horizontal) C start used with
    | none => simp [processHead,h0,h1,hc,hr] at h
    | some localResult =>
      have he : result=(⟨offset,node,localResult.basis,splitChildren node horizontal localResult.rank⟩,
          localResult.nextBit,localResult.nextEntry) := by simpa [processHead,h0,h1,hc,hr] using h.symm
      subst result
      exact ⟨rfl,rfl⟩

end SchurFormal.SubdivisionValue
