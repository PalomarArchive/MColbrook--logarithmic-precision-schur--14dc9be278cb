module
public import Schur.BFSReadyMarkerPartition
public import Schur.BFSLevelExceptions
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem numerical_marker_partition {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (p : Controls) (d : SweepData) (horizontal : Bool)
    (pre rest : List BlockNode) (node : BlockNode) (rank : Fin (node.order+1))
    (ctx : SweepContext k s p d horizontal) (layout : SweepStaticLayout d)
    (partition : MarkerPartition s.memory d.n d.markers (pre++node::rest))
    (hpc : s.pc=controlLabel k 74 (by decide)) (hFlag : s.naturals 198=0)
    (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hStop : s.naturals 4=s.naturals 3+node.order)
    (hOrder : s.naturals 5=node.order) (hRank : s.naturals 196=rank.val) :
    let T := 5+readyBodySteps node.order rank.val (decide (s.naturals 197≠0))
    let f := runFrom (levelProgram k) A tape s T
    f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.naturals 3=s.naturals 4 ∧
      f.naturals 8=s.naturals 8+(if 0<rank.val ∧ rank.val<node.order then 1 else 0) ∧
      f.naturals 7=s.naturals 199 ∧ SweepControlFrame k s f ∧
      MarkerPartition f.memory d.n d.markers (pre++splitChildren node horizontal rank++rest) ∧
      (∀i,i≠SweepBuffer.frame → i≠.cells → i≠.markers → ∀a,InSweepBuffer d.buffers d.n i a →
        f.memory a=s.memory a) ∧
      (∀a,a<d.frame → a<d.cells → a<d.markers → a<d.localBasis → f.memory a=s.memory a) := by
  let u := numericalDecodeAfter k s
  have admissible : s.naturals 196 ≤ s.naturals 5 := by
    rw [hRank,hOrder]
    exact Nat.le_of_lt_succ rank.isLt
  have decoded := numerical_decode_steps k A tape s hpc ctx.status ctx.zero hFlag admissible
  have low (r : Fin ((levelProgram k).extraNaturals+3)) (h6 : r≠6) (h7 : r≠7) :
      u.naturals r=s.naturals r := by
    simp [u,numericalDecodeAfter,Function.update_apply,h6,h7]
  have controls : SweepControlFrame k s u := by
    refine ⟨ctx.status,rfl,?_,fun _ _=>rfl⟩
    intro r hr
    apply low r
    · intro eq;have hv:=congrArg Fin.val eq;change r.val=6 at hv
      dsimp only [FixedSweepNatural] at hr;omega
    · intro eq;have hv:=congrArg Fin.val eq;change r.val=7 at hv
      dsimp only [FixedSweepNatural] at hr;omega
  have uc := SweepContext.control_frame k s u p d horizontal ctx controls
  have pc : u.pc=controlLabel k (if decide (s.naturals 197≠0) then 79 else 90)
      (by split_ifs <;>decide) := by
    by_cases e:s.naturals 197=0 <;>simp [u,numericalDecodeAfter,e]
  have start : u.naturals 3=(pre.map BlockNode.order).sum := by
    simpa [u,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hStart
  have stop : u.naturals 4=u.naturals 3+node.order := by
    simpa [u,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hStop
  have order : u.naturals 5=node.order := by
    simpa [u,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hOrder
  have r : u.naturals 6=rank.val := by
    simpa [u,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hRank
  obtain ⟨fpc,fs,fp,fb,fstart,fcount,fused,fframe,fpartition,foutside,fprefix⟩ :=
    ready_marker_partition k A tape u p d horizontal (decide (s.naturals 197≠0)) pre rest node rank
      uc layout partition pc start stop order r
  dsimp only
  rw [Operational.runFrom_add,decoded]
  refine ⟨fpc,fs,fp,fb,?_,?_,?_,SweepControlFrame.trans k s u _ controls fframe,fpartition,foutside,fprefix⟩
  · exact fstart.trans (low 4
      (by intro eq;have hv:=congrArg Fin.val eq;change (4:ℕ)=6 at hv;omega)
      (by intro eq;have hv:=congrArg Fin.val eq;change (4:ℕ)=7 at hv;omega))
  · have h8 : u.naturals 8=s.naturals 8 := low 8
      (by intro eq;have hv:=congrArg Fin.val eq;change (8:ℕ)=6 at hv;omega)
      (by intro eq;have hv:=congrArg Fin.val eq;change (8:ℕ)=7 at hv;omega)
    exact fcount.trans (congrArg (fun x=>x+(if 0<rank.val ∧ rank.val<node.order then 1 else 0)) h8)
  · have used : u.naturals 7=s.naturals 199 := by
      simp [u,numericalDecodeAfter,Function.update_apply]
    exact fused.trans used

end SchurFormal.BFSLevelVM
