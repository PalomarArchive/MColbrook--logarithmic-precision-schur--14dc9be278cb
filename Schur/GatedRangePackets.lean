module
public import Schur.LocalRankProbe
public import Schur.RequestedProcessBlocks
public section
namespace SchurFormal.SubdivisionValue
open Gaussian RandomWordVM
set_option backward.isDefEq.respectTransparency false

/-- A finite packet event is charged only after the actual deterministic rank
prefix succeeds, its range is nontrivial, and the entry reservation succeeds. -/
@[expose] def GatedRangePackets {cap n : ℕ} (tape : FairBitTape cap)
    (c : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (nodes : List BlockNode) (initialBit initialEntry : ℕ) (zeta t : ℝ) : Prop :=
  ∀ before frames node rest bits entries,
    BlockPrefix tape c horizontal S nodes initialBit initialEntry before frames (node::rest) bits entries →
    1 < node.order →
    ∀ C : Matrix (Fin node.order) (Fin node.order) ℂ,
      extractBlockValue S (before.map BlockNode.order).sum node.order=some C →
    ∀ r : ℕ,
      localRankValue c.b c.newtonCount c.magnitude horizontal (node.cell.midpoint horizontal) C=some r →
      RangeHistoryAdmissible
        (Matrix.toEuclideanCLM (n:=Fin node.order) (𝕜:=ℂ)
          (spectralCutProjector C horizontal (node.cell.midpoint horizontal))) r →
      r < node.order → entries+node.order*r ≤ c.entryCap →
      RangeSampleWitness node.order r c.b c.seriesCount c.ell c.wordWidth
        (Matrix.toEuclideanCLM (n:=Fin node.order) (𝕜:=ℂ)
          (spectralCutProjector C horizontal (node.cell.midpoint horizontal)))
        zeta t (segmentTape tape bits ((node.order*r)*(c.wordWidth+c.wordWidth)))

theorem gatedRangePackets_to_reachable {cap n : ℕ} (tape : FairBitTape cap)
    (c : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (nodes : List BlockNode) (initialBit initialEntry : ℕ) (zeta t : ℝ)
    (hcap : c.entryCap=n^3) (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n)
    (hbudget : EntryBudget n nodes initialEntry)
    (hProbe : ∀ before frames node rest bits entries,
      BlockPrefix tape c horizontal S nodes initialBit initialEntry before frames (node::rest) bits entries →
      1 < node.order → ∀ C : Matrix (Fin node.order) (Fin node.order) ℂ,
        extractBlockValue S (before.map BlockNode.order).sum node.order=some C →
      ∀ r,RangeHistoryAdmissible
        (Matrix.toEuclideanCLM (n:=Fin node.order) (𝕜:=ℂ)
          (spectralCutProjector C horizontal (node.cell.midpoint horizontal))) r →
        localRankValue c.b c.newtonCount c.magnitude horizontal (node.cell.midpoint horizontal) C=some r)
    (hPackets : GatedRangePackets tape c horizontal S nodes initialBit initialEntry zeta t) :
    ReachableRangePackets tape c horizontal S nodes initialBit initialEntry zeta t := by
  intro before frames node rest bits entries hp hl C hC r hadm hr
  have hprobe := hProbe before frames node rest bits entries hp hl C hC r hadm
  let rank : Fin (node.order+1) := ⟨r,by omega⟩
  have hnt : ¬(rank.val=0 ∨ rank.val=node.order) := by
    have hposR := hadm.1
    change ¬(r=0 ∨ r=node.order)
    omega
  have hreserve := BlockPrefix_packet_reservation hp hcap hpos hsum hbudget rank hnt
  exact hPackets before frames node rest bits entries hp hl C hC r hprobe hadm hr hreserve
end SchurFormal.SubdivisionValue
