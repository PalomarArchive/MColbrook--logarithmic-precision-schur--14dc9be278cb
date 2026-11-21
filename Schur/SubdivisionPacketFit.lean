module
public import Schur.SubdivisionLevelPrefixes
public import Schur.SubdivisionPrefixes
public import Schur.SubdivisionCounters
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem LevelPrefix_partition {cap n : ℕ} {tape : FairBitTape cap} {c : Controls}
    {initial s : State n} {k : ℕ} (hp : LevelPrefix tape c initial k s)
    (hpos : PositiveNodes initial.nodes) (hsum : (initial.nodes.map BlockNode.order).sum=n) :
    PositiveNodes s.nodes ∧ (s.nodes.map BlockNode.order).sum=n := by
  induction hp with
  | initial => exact ⟨hpos,hsum⟩
  | step previous nonscalar execution ih =>
    exact levelValue_some_partition tape c _ _ _ ih.1 execution

theorem LevelPrefix_entryBudget {cap n : ℕ} {tape : FairBitTape cap} {c : Controls}
    {initial s : State n} {k : ℕ} (hp : LevelPrefix tape c initial k s)
    (hcap : c.entryCap=n^3)
    (hpos : PositiveNodes initial.nodes) (hsum : (initial.nodes.map BlockNode.order).sum=n)
    (hbudget : EntryBudget n initial.nodes initial.usedEntries) :
    EntryBudget n s.nodes s.usedEntries := by
  induction hp with
  | initial => exact hbudget
  | step previous nonscalar execution ih =>
    have hPart := LevelPrefix_partition previous hpos hsum
    exact levelValue_some_entryBudget tape c _ _ _ hcap hPart.1 hPart.2 ih execution

theorem LevelPrefix_counters {cap n : ℕ} {tape : FairBitTape cap} {c : Controls}
    {initial s : State n} {k : ℕ} (hp : LevelPrefix tape c initial k s)
    (gridBits : ℕ) (hcounter : CounterShape c gridBits initial) : CounterShape c gridBits s := by
  induction hp with
  | initial => exact hcounter
  | step previous nonscalar execution ih =>
    exact levelValue_some_counters tape c _ gridBits _ _ ih execution

theorem BlockPrefix_packet_fits {cap n : ℕ} {tape : FairBitTape cap} {p : Controls}
    {horizontal : Bool} {S : Matrix (Fin n) (Fin n) ℂ} {nodes before : List BlockNode}
    {initialBit initialEntry bits entries : ℕ} {frames : List FrameData}
    {node : BlockNode} {rest : List BlockNode}
    (h : BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames (node::rest) bits entries)
    (hentryCap : p.entryCap=n^3) (hpos : PositiveNodes nodes)
    (hsum : (nodes.map BlockNode.order).sum=n) (hbudget : EntryBudget n nodes initialEntry)
    (gridBits : ℕ) (hstart : initialBit=2*p.wordWidth*initialEntry+gridBits)
    (hbitCap : 2*p.wordWidth*n^3+gridBits ≤ cap)
    (rank : Fin (node.order+1)) (hnt : ¬(rank.val=0 ∨ rank.val=node.order)) :
    bits+(node.order*rank.val)*(p.wordWidth+p.wordWidth) ≤ cap := by
  have hReserve := BlockPrefix_packet_reservation h hentryCap hpos hsum hbudget rank hnt
  rw [hentryCap] at hReserve
  have hBits := BlockPrefix_bit_entry_relation h hentryCap hpos hsum hbudget gridBits hstart
  calc
    _ = 2*p.wordWidth*(entries+node.order*rank.val)+gridBits := by rw [hBits]; ring
    _ ≤ 2*p.wordWidth*n^3+gridBits :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hReserve) _
    _ ≤ cap := hbitCap
end SchurFormal.SubdivisionValue
