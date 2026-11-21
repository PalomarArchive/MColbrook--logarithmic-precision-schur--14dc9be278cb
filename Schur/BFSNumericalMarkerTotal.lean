module
public import Schur.BFSNumericalMarkerPartition
public import Schur.BFSNumericalContinuationNaturalBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

structure NumericalMarkerReturn (k : LocalSplitKernel) (s f : MachineState (levelProgram k))
    (d : SweepData) (horizontal : Bool) (pre rest : List BlockNode) (node : BlockNode) : Prop where
  status : f.status=.running
  precision : f.precision=s.precision
  bits : f.usedBits=s.usedBits
  naturals : ∀r,FixedSweepNatural r.val → r≠23 → f.naturals r=s.naturals r
  reals : ∀r,FixedSweepReal r.val → f.reals r=s.reals r
  memory_live : ∀i,i≠SweepBuffer.frame → i≠.cells → i≠.markers → ∀a,
    InSweepBuffer d.buffers d.n i a → f.memory a=s.memory a
  memory_prefix : ∀a,a<d.frame → a<d.cells → a<d.markers → a<d.localBasis → f.memory a=s.memory a
  outcome : (f.pc=controlLabel k 1199 (by decide) ∧ f.naturals 23=1 ∧ f.memory=s.memory) ∨
    ∃rank : Fin (node.order+1),rank.val=s.naturals 196 ∧
      f.pc=controlLabel k 12 (by decide) ∧ f.naturals 3=s.naturals 4 ∧
      f.naturals 8=s.naturals 8+(if 0<rank.val ∧ rank.val<node.order then 1 else 0) ∧
      f.naturals 7=s.naturals 199 ∧ f.naturals 23=s.naturals 23 ∧
      MarkerPartition f.memory d.n d.markers (pre++splitChildren node horizontal rank++rest)

theorem numerical_marker_total {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (p : Controls) (d : SweepData) (horizontal : Bool)
    (pre rest : List BlockNode) (node : BlockNode)
    (ctx : SweepContext k s p d horizontal) (layout : SweepStaticLayout d)
    (partition : MarkerPartition s.memory d.n d.markers (pre++node::rest))
    (hpc : s.pc=controlLabel k 74 (by decide))
    (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hStop : s.naturals 4=s.naturals 3+node.order) (hOrder : s.naturals 5=node.order) :
    NumericalMarkerReturn k s
      (runFrom (levelProgram k) A tape s
        (numericalContinuationSteps node.order (s.naturals 196) (s.naturals 197) (s.naturals 198)))
      d horizontal pre rest node := by
  by_cases flag : s.naturals 198=0
  · by_cases rankBound : s.naturals 196 ≤ node.order
    · let rank : Fin (node.order+1) := ⟨s.naturals 196,by omega⟩
      obtain ⟨pc,status,precision,bits,start,count,entries,frame,markers,live,small⟩ :=
        numerical_marker_partition k A tape s p d horizontal pre rest node rank ctx layout partition
          hpc flag hStart hStop hOrder rfl
      simp only [numericalContinuationSteps,if_pos flag,if_pos rankBound]
      refine ⟨status,precision,bits,fun r hr _=>frame.naturals r hr,frame.reals,live,small,?_⟩
      right
      exact ⟨rank,rfl,pc,start,count,entries,frame.naturals 23 (by norm_num [FixedSweepNatural]),markers⟩
    · have nativeRank : s.naturals 5<s.naturals 196 := by rw [hOrder];omega
      simp only [numericalContinuationSteps,if_pos flag,if_neg rankBound]
      rw [rank_failure_return k A tape s hpc ctx.status ctx.zero flag nativeRank]
      refine ⟨ctx.status,rfl,rfl,?_,fun _ _=>rfl,fun _ _ _ _ _ _=>rfl,
        fun _ _ _ _ _=>rfl,Or.inl ⟨rfl,?_,rfl⟩⟩
      · intro r hr h23
        have h6 : r≠6 := by
          intro eq;have hv:=congrArg Fin.val eq;change r.val=6 at hv
          dsimp only [FixedSweepNatural] at hr;omega
        simp [rankExceptionAfter,Function.update_apply,h6,h23]
      · simp [rankExceptionAfter,Function.update_apply]
  · simp only [numericalContinuationSteps,if_neg flag]
    rw [numerical_failure_return k A tape s hpc ctx.status ctx.zero flag]
    refine ⟨ctx.status,rfl,rfl,?_,fun _ _=>rfl,fun _ _ _ _ _ _=>rfl,
      fun _ _ _ _ _=>rfl,Or.inl ⟨rfl,?_,rfl⟩⟩
    · intro r _ h23
      simp [exceptionFlagAfter,Function.update_apply,h23]
    · simp [exceptionFlagAfter,Function.update_apply]

end SchurFormal.BFSLevelVM
