module
public import Schur.BFSLoadedParentAllPaths
public import Schur.BFSAllPathsSweepComposition
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

theorem all_paths_parent_updates_invariant
    (initial s f:MachineState actualLevelProgram) (p:Controls) (d:SweepData) (horizontal:Bool)
    (old pre rest children:List BlockNode) (node:BlockNode) (gridBits M:ℕ)
    (inv:AllPathsSweepInvariant initial s p d horizontal old gridBits M pre (node::rest))
    (childrenSum:(children.map BlockNode.order).sum=(pre.map BlockNode.order).sum)
    (count:s.naturals 8=(children++node::rest).length)
    (frame:AllPathParentFrame actualLocalSplitKernel s f d)
    (out:AllPathParentOutcome s f p d horizontal children rest node)
    (native:∀r,f.naturals r≤M):
    AllPathsSweepAbort p f ∨
      AllPathsSweepInvariant initial f p d horizontal old gridBits M (pre++[node]) rest:=by
  rcases out.outcome with abort|normal
  · exact Or.inl ⟨abort.1,out.status,frame.precision.trans inv.context.precision,abort.2⟩
  obtain ⟨rank,pc,start,number,entries,budget,bits,ctx,markers⟩:=normal
  have snapshot:MarkerPartition f.memory d.n d.snapshot old:=by
    apply MarkerPartition.memory_frame s.memory f.memory d.n d.snapshot old inv.snapshot
    intro i hi
    apply frame.memory_live .snapshot (by decide) (by decide) (by decide)
    change d.snapshot≤d.snapshot+i ∧ d.snapshot+i<d.snapshot+(d.n+1)
    omega
  have control:SweepControlFrame actualLocalSplitKernel s f:=by
    refine ⟨out.status,frame.precision,?_,frame.reals⟩
    intro r hr
    by_cases he:r=23
    · subst r
      exact ctx.flag.trans inv.context.flag.symm
    · exact frame.naturals r hr he
  have controls:=SweepControlFrame.trans actualLocalSplitKernel initial s f inv.controls control
  have newStart:f.naturals 3=((pre++[node]).map BlockNode.order).sum:=by
    rw [start,inv.start]
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]
  have newSum:((children++splitChildren node horizontal rank).map BlockNode.order).sum=
      ((pre++[node]).map BlockNode.order).sum:=by
    simp only [List.map_append,List.sum_append,splitChildren_sum,childrenSum,
      List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]
  have newCount:f.naturals 8=((children++splitChildren node horizontal rank)++rest).length:=by
    rw [count] at number
    have rankBound:rank.val≤node.order:=Nat.le_of_lt_succ rank.isLt
    by_cases trivial:rank.val=0 ∨ rank.val=node.order
    · have interior:¬(0<rank.val ∧ rank.val<node.order):=by omega
      have length:(splitChildren node horizontal rank).length=1:=by rw [splitChildren_length,if_pos trivial]
      simp only [List.length_append,List.length_cons,if_neg interior] at number
      simp only [List.length_append,length]
      omega
    · have interior:0<rank.val ∧ rank.val<node.order:=by omega
      have length:(splitChildren node horizontal rank).length=2:=by rw [splitChildren_length,if_neg trivial]
      simp only [List.length_append,List.length_cons,if_pos interior] at number
      simp only [List.length_append,length]
      omega
  have newBits:f.usedBits=2*p.wordWidth*(f.naturals 7)+gridBits:=by
    rw [bits,inv.bit_ledger]
    calc
      2*p.wordWidth*(s.naturals 7)+gridBits+2*p.wordWidth*(f.naturals 7-s.naturals 7)=
          2*p.wordWidth*(s.naturals 7+(f.naturals 7-s.naturals 7))+gridBits:=by ring
      _=2*p.wordWidth*(f.naturals 7)+gridBits:=by rw [Nat.add_sub_of_le budget.1]
  right
  refine ⟨ctx,pc,?_,snapshot,newStart,?_,budget.2,newBits,out.storage,controls,native⟩
  · simpa only [List.append_assoc,List.singleton_append] using inv.old_decomposition
  · exact ⟨children++splitChildren node horizontal rank,markers,newSum,newCount⟩

end SchurFormal.BFSLevelVM
