module
public import Schur.BFSLevelBoundaryFull
public import Schur.BFSLevelScalarBlock
public import Schur.BFSScalarFrameAppend
public import Schur.BFSPhysicalFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue MultiplyVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- A complete scalar-parent visit scans the old snapshot, stores its single
identity entry and advances. It makes no numerical or random call. -/
theorem scalar_parent_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState (levelProgram k))
    (nodes pre post : List BlockNode) (node : BlockNode) (n marker : ℕ)
    (hparts : nodes=pre++node::post) (hpos : PositiveNodes nodes)
    (hsum : (nodes.map BlockNode.order).sum=n) (horder : node.order=1)
    (hpc : s.pc=controlLabel k 12 (by decide)) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hm : s.naturals 12=marker)
    (hstart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hreal : realValue (s.reals 8)=0)
    (hmarkers : ∀ j, j ≤ n →
      (realValue (s.memory (marker+j))=0 ↔ partitionMarker nodes n j=false)) :
    ∃ T, T ≤ 25 ∧
      let f := runFrom (levelProgram k) A tape s T
      f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.naturals 3=s.naturals 3+1 ∧
      f.memory=Function.update s.memory (address (s.naturals 10) n (s.naturals 3) (s.naturals 3))
        (s.reals 9) ∧
      (∀ r : Fin ((levelProgram k).extraNaturals+3), (r.val<32 ∨ 43 ≤ r.val) →
        r≠3 → r≠4 → r≠5 → f.naturals r=s.naturals r) ∧
      (∀ r : Fin (levelProgram k).realRegisters, r≠16 → f.reals r=s.reals r) ∧
      CounterFrame k s f := by
  have hTotal : (pre.map BlockNode.order).sum+node.order+
      (post.map BlockNode.order).sum=n := by
    simpa only [hparts,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      Nat.add_assoc] using hsum
  have hlt : s.naturals 3<s.naturals 0 := by omega
  let first := loopTestAfter k s
  have hFirst := loop_test_steps k A tape s hpc hs
  have hFirstPC : first.pc=controlLabel k 13 (by decide) := by
    simp [first,loopTestAfter,hlt]
  obtain ⟨T,hT,hPC,hStatus,hStop,hFlag,hMemory,hPrecision,hBits,hNat,hReal⟩ :=
    level_boundary_parent_full k A tape first nodes pre post node n marker
      hparts hpos hsum hFirstPC hs hn hm hstart hz h1 h2 hreal hmarkers
  let middle := runFrom (levelProgram k) A tape first T
  change middle.pc=controlLabel k 16 (by decide) at hPC
  have hMiddle (r : Fin ((levelProgram k).extraNaturals+3)) (hr : r.val<32 ∨ 43 ≤ r.val) :
      middle.naturals r=s.naturals r := hNat r hr
  have hMiddleZero : middle.naturals 30=0 :=
    (hMiddle 30 (Or.inl (by change 30<32;decide))).trans hz
  have hMiddleOne : middle.naturals 31=1 :=
    (hMiddle 31 (Or.inl (by change 31<32;decide))).trans h1
  have hMiddleTwo : middle.naturals 29=2 :=
    (hMiddle 29 (Or.inl (by change 29<32;decide))).trans h2
  have hMiddleStart : middle.naturals 3=s.naturals 3 :=
    hMiddle 3 (Or.inl (by change 3<32;decide))
  have hSize : middle.naturals 40-middle.naturals 3=1 := by
    rw [hMiddleStart,hStop,hstart,horder]
    omega
  have hScalar := scalar_block_steps k A tape middle hPC hStatus hMiddleZero hMiddleOne
    hMiddleTwo hFlag hSize
  let final := scalarBlockAfter k middle
  have hRun : runFrom (levelProgram k) A tape s (1+T+11)=final := by
    rw [Operational.runFrom_add,Operational.runFrom_add,hFirst,hScalar]
  obtain ⟨hFinalPC,hFinalStatus,hFinalPrecision,hFinalBits,hFinalStart,hCounters⟩ :=
    scalarBlockAfter_frame k middle
  refine ⟨1+T+11,by omega,?_⟩
  dsimp only
  rw [hRun]
  refine ⟨hFinalPC,hFinalStatus.trans hStatus,hFinalPrecision.trans hPrecision,
    hFinalBits.trans hBits,?_,?_,?_,?_,?_⟩
  · rw [hFinalStart,hStop,hstart,horder]
  · rw [scalarBlockAfter_memory,hMemory]
    have hN := hMiddle 0 (Or.inl (by change 0<32;decide))
    have hY := hMiddle 10 (Or.inl (by change 10<32;decide))
    have hNine := hReal 9 (by intro heq; have hv:=congrArg Fin.val heq; change (9:ℕ)=16 at hv; omega)
    change middle.reals 9=s.reals 9 at hNine
    simp only [first,loopTestAfter] at hN hY ⊢
    rw [hN,hn,hY,hMiddleStart,hNine]
    simp [address,Nat.add_comm,Nat.mul_comm]
  · intro r hr h3 h4 h5
    change final.naturals r=s.naturals r
    have h32 : r≠32 := by
      intro heq; have hv:=congrArg Fin.val heq; change r.val=32 at hv; omega
    have hf : final.naturals r=middle.naturals r := by
      simp [final,scalarBlockAfter,advanceAfter,scalarFrameAfter,boundaryDecodeAfter,
        Function.update_apply,h3,h4,h5,h32]
    exact hf.trans (hMiddle r hr)
  · intro r hr
    exact hReal r hr
  · exact ⟨(hCounters.1.trans (hMiddle 58 (Or.inr (by change 43 ≤ 58;decide)))),
      (hCounters.2.trans (hMiddle 59 (Or.inr (by change 43 ≤ 59;decide))))⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
