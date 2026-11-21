module
public import Schur.BFSProcessHead
public import Schur.ExecutionComposition
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Composition of concrete one-parent execution refinements along the source fold.
The head premise is a subroutine proof obligation, not an assumption of Main. -/
theorem processBlocks_some_execution {P : Program} {inputOrder cap n : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (p : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ) (cost : BlockNode→ℕ)
    (I : List FrameData→List BlockNode→ℕ→ℕ→ℕ→MachineState P→Prop)
    (hHead : ∀frames node rest offset bits used s head,
      I frames (node::rest) offset bits used s →
      processHead tape p horizontal S node offset bits used=some head →
      ∃T,T≤cost node ∧
        I (frames++[head.1]) rest (offset+node.order) head.2.1 head.2.2 (runFrom P A tape s T))
    (nodes : List BlockNode) (frames : List FrameData) (offset bits used : ℕ)
    (s : MachineState P) (result : List FrameData×ℕ×ℕ)
    (hI : I frames nodes offset bits used s)
    (hSome : processBlocks tape p horizontal S nodes offset bits used=some result) :
    ∃T,T≤(nodes.map cost).sum ∧
      I (frames++result.1) [] (offset+(nodes.map BlockNode.order).sum)
        result.2.1 result.2.2 (runFrom P A tape s T) := by
  induction nodes generalizing frames offset bits used s result with
  | nil =>
    by_cases hoff : offset=n
    · have hresult : result=([],bits,used) := by simpa [processBlocks,hoff] using hSome.symm
      subst result
      refine ⟨0,le_rfl,?_⟩
      simpa only [List.append_nil,List.map_nil,List.sum_nil,Nat.add_zero,runFrom] using hI
    · simp [processBlocks,hoff] at hSome
  | cons node rest ih =>
    obtain ⟨head,tail,hFirst,hTail,hresult⟩ :=
      processBlocks_some_head tape p horizontal S node rest offset bits used result hSome
    obtain ⟨T₁,hT₁,hNext⟩ := hHead frames node rest offset bits used s head hI hFirst
    obtain ⟨T₂,hT₂,hDone⟩ := ih (frames++[head.1]) (offset+node.order) head.2.1 head.2.2
      (runFrom P A tape s T₁) tail hNext hTail
    refine ⟨T₁+T₂,?_,?_⟩
    · simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add hT₁ hT₂
    · rw [runFrom_add]
      simpa only [hresult,List.map_cons,List.sum_cons,Nat.add_assoc,List.append_assoc,
        List.singleton_append] using hDone

end SchurFormal.BFSPhysical
