module
public import Schur.SubdivisionPrefixes
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem BlockPrefix_process_complete {cap n : ℕ}
    (tape : FairBitTape cap) (p : Controls) (horizontal : Bool)
    (S : Matrix (Fin n) (Fin n) ℂ) (nodes : List BlockNode)
    (initialBit initialEntry : ℕ) (hpos : PositiveNodes nodes)
    (hsum : (nodes.map BlockNode.order).sum=n) (FrameGood : FrameData→Prop)
    (hScalar : ∀ before frames node rest bits entries,
      BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames (node::rest) bits entries →
      node.order=1 →
      FrameGood ⟨(before.map BlockNode.order).sum,node,1,[node]⟩)
    (hSplit : ∀ before frames node rest bits entries,
      BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames (node::rest) bits entries →
      1 < node.order →
      ∃ (C : Matrix (Fin node.order) (Fin node.order) ℂ) (out : LocalSplitResult node.order),
        extractBlockValue S (before.map BlockNode.order).sum node.order=some C ∧
        localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
          p.magnitude horizontal (node.cell.midpoint horizontal) C bits entries=some out ∧
        FrameGood ⟨(before.map BlockNode.order).sum,node,out.basis,splitChildren node horizontal out.rank⟩) :
    ∃ work : List FrameData×ℕ×ℕ,
      processBlocks tape p horizontal S nodes 0 initialBit initialEntry=some work ∧
      (∀ frame∈work.1,FrameGood frame) ∧
      BlockPrefix tape p horizontal S nodes initialBit initialEntry nodes work.1 [] work.2.1 work.2.2 := by
  have aux : ∀ rest before frames bits entries,
      BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames rest bits entries →
      ∃ work : List FrameData×ℕ×ℕ,
        processBlocks tape p horizontal S rest (before.map BlockNode.order).sum bits entries=some work ∧
        (∀ frame∈work.1,FrameGood frame) ∧
        BlockPrefix tape p horizontal S nodes initialBit initialEntry
          (before++rest) (frames++work.1) [] work.2.1 work.2.2 := by
    intro rest
    induction rest with
    | nil =>
      intro before frames bits entries hp
      have he := BlockPrefix_old_decomposition hp
      have hend : (before.map BlockNode.order).sum=n := by rw [he] at hsum; simpa only [List.append_nil] using hsum
      refine ⟨([],bits,entries),?_,by simp,?_⟩
      · simp only [processBlocks,ite_eq_left hend]
      · simpa only [List.append_nil] using hp
    | cons node rest ih =>
      intro before frames bits entries hp
      have he := BlockPrefix_old_decomposition hp
      have hnode : 0 < node.order := hpos node (by rw [he]; simp)
      have hn0 : node.order≠0 := by omega
      by_cases hs : node.order=1
      · let frame : FrameData := ⟨(before.map BlockNode.order).sum,node,1,[node]⟩
        have hnext := BlockPrefix.scalar hp hs
        obtain ⟨work,hwork,hgood,hfinal⟩ := ih (before++[node]) (frames++[frame]) bits entries hnext
        have hoff : ((before++[node]).map BlockNode.order).sum=
            (before.map BlockNode.order).sum+node.order := by simp
        rw [hoff] at hwork
        refine ⟨(frame::work.1,work.2.1,work.2.2),?_,?_,?_⟩
        · simp only [processBlocks,ite_eq_right hn0,ite_eq_left hs,optionDo_some_iff]
          exact ⟨work,hwork,rfl⟩
        · intro f hf
          rcases List.mem_cons.mp hf with hhead|htail
          · subst f
            exact hScalar before frames node rest bits entries hp hs
          · exact hgood f htail
        · simpa only [List.append_assoc,List.cons_append,List.nil_append] using hfinal
      · have hl : 1 < node.order := by omega
        obtain ⟨C,out,hC,hout,hcert⟩ := hSplit before frames node rest bits entries hp hl
        let frame : FrameData := ⟨(before.map BlockNode.order).sum,node,out.basis,
          splitChildren node horizontal out.rank⟩
        have hnext := BlockPrefix.split hp hl C hC out hout
        obtain ⟨work,hwork,hgood,hfinal⟩ := ih (before++[node]) (frames++[frame])
          out.nextBit out.nextEntry hnext
        have hoff : ((before++[node]).map BlockNode.order).sum=
            (before.map BlockNode.order).sum+node.order := by simp
        rw [hoff] at hwork
        refine ⟨(frame::work.1,work.2.1,work.2.2),?_,?_,?_⟩
        · simp only [processBlocks,ite_eq_right hn0,ite_eq_right hs,optionDo_some_iff]
          exact ⟨C,hC,out,hout,work,hwork,rfl⟩
        · intro f hf
          rcases List.mem_cons.mp hf with hhead|htail
          · subst f
            exact hcert
          · exact hgood f htail
        · simpa only [List.append_assoc,List.cons_append,List.nil_append] using hfinal
  obtain ⟨work,hw,hg,hp⟩ := aux nodes [] [] initialBit initialEntry (BlockPrefix.initial)
  exact ⟨work,hw,hg,by simpa only [List.nil_append] using hp⟩
end SchurFormal.SubdivisionValue
