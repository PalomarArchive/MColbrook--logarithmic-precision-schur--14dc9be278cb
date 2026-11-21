module
public import Schur.LocalSplitRequestEdges
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem split_block_request_edge (b : FiniteBlock splitShape) (hb : b∈splitBlocks)
    (i : Fin (b.source.extraLabels+1)) :
    InstructionLabelsSafe (RequestEdge (b.labels i)) (blockBody b i) := by
  simp only [splitBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine block_request_edge_outside shiftBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<35 at hj
      change ¬((130 ≤ 300+j.val ∧ 300+j.val ≤ 141) ∨
        (3200 ≤ 300+j.val ∧ 300+j.val ≤ 3206) ∨ 300+j.val=3219)
      omega
    · change ¬RequestWindow (50:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside newtonBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<2500 at hj
      change ¬((130 ≤ 400+j.val ∧ 400+j.val ≤ 141) ∨
        (3200 ≤ 400+j.val ∧ 400+j.val ≤ 3206) ∨ 400+j.val=3219)
      omega
    · change ¬RequestWindow (65:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside fillIBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<11 at hj
      change ¬((130 ≤ 3000+j.val ∧ 3000+j.val ≤ 141) ∨
        (3200 ≤ 3000+j.val ∧ 3000+j.val ≤ 3206) ∨ 3000+j.val=3219)
      omega
    · change ¬RequestWindow (70:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside diagonalIBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<11 at hj
      change ¬((130 ≤ 3020+j.val ∧ 3020+j.val ≤ 141) ∨
        (3200 ≤ 3020+j.val ∧ 3020+j.val ≤ 3206) ∨ 3020+j.val=3219)
      omega
    · change ¬RequestWindow (80:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside subtractBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<19 at hj
      change ¬((130 ≤ 3040+j.val ∧ 3040+j.val ≤ 141) ∨
        (3200 ≤ 3040+j.val ∧ 3040+j.val ≤ 3206) ∨ 3040+j.val=3219)
      omega
    · change ¬RequestWindow (90:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside halfBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<19 at hj
      change ¬((130 ≤ 3060+j.val ∧ 3060+j.val ≤ 141) ∨
        (3200 ≤ 3060+j.val ∧ 3060+j.val ≤ 3206) ∨ 3060+j.val=3219)
      omega
    · change ¬RequestWindow (100:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside scanPBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<13 at hj
      change ¬((130 ≤ 3080+j.val ∧ 3080+j.val ≤ 141) ∨
        (3200 ≤ 3080+j.val ∧ 3080+j.val ≤ 3206) ∨ 3080+j.val=3219)
      omega
    · change ¬RequestWindow (110:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside rankBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<76 at hj
      change ¬((130 ≤ 3100+j.val ∧ 3100+j.val ≤ 141) ∨
        (3200 ≤ 3100+j.val ∧ 3100+j.val ≤ 3206) ∨ 3100+j.val=3219)
      omega
    · change ¬RequestWindow (120:Fin 6000)
      norm_num [RequestWindow]
  · exact sampler_request_edge i
  · refine block_request_edge_outside fillOBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<11 at hj
      change ¬((130 ≤ 3700+j.val ∧ 3700+j.val ≤ 141) ∨
        (3200 ≤ 3700+j.val ∧ 3700+j.val ≤ 3206) ∨ 3700+j.val=3219)
      omega
    · change ¬RequestWindow (160:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside copyOBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<41 at hj
      change ¬((130 ≤ 3720+j.val ∧ 3720+j.val ≤ 141) ∨
        (3200 ≤ 3720+j.val ∧ 3720+j.val ≤ 3206) ∨ 3720+j.val=3219)
      omega
    · change ¬RequestWindow (180:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside scanOBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<13 at hj
      change ¬((130 ≤ 3770+j.val ∧ 3770+j.val ≤ 141) ∨
        (3200 ≤ 3770+j.val ∧ 3770+j.val ≤ 3206) ∨ 3770+j.val=3219)
      omega
    · change ¬RequestWindow (190:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside multiplyBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<81 at hj
      change ¬((130 ≤ 3800+j.val ∧ 3800+j.val ≤ 141) ∨
        (3200 ≤ 3800+j.val ∧ 3800+j.val ≤ 3206) ∨ 3800+j.val=3219)
      omega
    · change ¬RequestWindow (200:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside scanABlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<13 at hj
      change ¬((130 ≤ 3900+j.val ∧ 3900+j.val ≤ 141) ∨
        (3200 ≤ 3900+j.val ∧ 3900+j.val ≤ 3206) ∨ 3900+j.val=3219)
      omega
    · change ¬RequestWindow (210:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside factorBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<1501 at hj
      change ¬((130 ≤ 4000+j.val ∧ 4000+j.val ≤ 141) ∨
        (3200 ≤ 4000+j.val ∧ 4000+j.val ≤ 3206) ∨ 4000+j.val=3219)
      omega
    · change ¬RequestWindow (220:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside scanUBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<13 at hj
      change ¬((130 ≤ 5510+j.val ∧ 5510+j.val ≤ 141) ∨
        (3200 ≤ 5510+j.val ∧ 5510+j.val ≤ 3206) ∨ 5510+j.val=3219)
      omega
    · change ¬RequestWindow (230:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside scanRBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<13 at hj
      change ¬((130 ≤ 5530+j.val ∧ 5530+j.val ≤ 141) ∨
        (3200 ≤ 5530+j.val ∧ 5530+j.val ≤ 3206) ∨ 5530+j.val=3219)
      omega
    · change ¬RequestWindow (240:Fin 6000)
      norm_num [RequestWindow]
  · refine block_request_edge_outside adjointBlock ?_ ?_ i
    · intro j
      have hj:=j.isLt
      change j.val<41 at hj
      change ¬((130 ≤ 5600+j.val ∧ 5600+j.val ≤ 141) ∨
        (3200 ≤ 5600+j.val ∧ 5600+j.val ≤ 3206) ∨ 5600+j.val=3219)
      omega
    · change ¬RequestWindow (5999:Fin 6000)
      norm_num [RequestWindow]

theorem split_request_edge (pc : Fin 6000) :
    InstructionLabelsSafe (RequestEdge pc) (splitProgram.code pc) := by
  change InstructionLabelsSafe (RequestEdge pc) (linkedCode (s:=splitShape) splitFallback splitBlocks pc)
  exact linkedCode_edge_safe (shape:=splitShape) splitFallback splitBlocks RequestEdge
    fallback_request_edge split_block_request_edge pc

theorem transition_request_predecessor {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram)
    (window : RequestWindow (transition splitProgram A tape s).pc)
    (running : (transition splitProgram A tape s).status=.running) :
    requestPredecessor (transition splitProgram A tape s).pc=s.pc.val :=
  transition_running_labels (P:=splitProgram) A tape s (RequestEdge s.pc)
    (split_request_edge s.pc) running window

end SchurFormal.LocalSplitVM.RequestFlow
