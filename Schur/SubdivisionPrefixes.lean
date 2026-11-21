module
public import Schur.SubdivisionEntryBudget
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

inductive BlockPrefix {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (nodes : List BlockNode) (initialBit initialEntry : ℕ) :
    List BlockNode→List FrameData→List BlockNode→ℕ→ℕ→Prop
  | initial : BlockPrefix tape p horizontal S nodes initialBit initialEntry
      [] [] nodes initialBit initialEntry
  | scalar {before : List BlockNode} {frames : List FrameData} {node : BlockNode}
      {rest : List BlockNode} {bits entries : ℕ}
      (previous : BlockPrefix tape p horizontal S nodes initialBit initialEntry
        before frames (node::rest) bits entries) (hs : node.order=1) :
      BlockPrefix tape p horizontal S nodes initialBit initialEntry
        (before++[node]) (frames++[⟨(before.map BlockNode.order).sum,node,1,[node]⟩]) rest bits entries
  | split {before : List BlockNode} {frames : List FrameData} {node : BlockNode}
      {rest : List BlockNode} {bits entries : ℕ}
      (previous : BlockPrefix tape p horizontal S nodes initialBit initialEntry
        before frames (node::rest) bits entries) (hl : 1 < node.order)
      (C : Matrix (Fin node.order) (Fin node.order) ℂ)
      (hC : extractBlockValue S (before.map BlockNode.order).sum node.order=some C)
      (out : LocalSplitResult node.order)
      (hLocal : localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
        p.magnitude horizontal (node.cell.midpoint horizontal) C bits entries=some out) :
      BlockPrefix tape p horizontal S nodes initialBit initialEntry
        (before++[node])
        (frames++[⟨(before.map BlockNode.order).sum,node,out.basis,splitChildren node horizontal out.rank⟩])
        rest out.nextBit out.nextEntry

theorem BlockPrefix_old_decomposition {cap n : ℕ} {tape : FairBitTape cap} {p : Controls}
    {horizontal : Bool} {S : Matrix (Fin n) (Fin n) ℂ} {nodes before rest : List BlockNode}
    {initialBit initialEntry bits entries : ℕ} {frames : List FrameData}
    (h : BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames rest bits entries) :
    nodes=before++rest := by
  induction h with
  | initial => rfl
  | scalar previous hs ih => simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih
  | split previous hl C hC out hLocal ih =>
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih

theorem BlockPrefix_old_frames {cap n : ℕ} {tape : FairBitTape cap} {p : Controls}
    {horizontal : Bool} {S : Matrix (Fin n) (Fin n) ℂ} {nodes before rest : List BlockNode}
    {initialBit initialEntry bits entries : ℕ} {frames : List FrameData}
    (h : BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames rest bits entries) :
    frames.map FrameData.oldNode=before := by
  induction h with
  | initial => rfl
  | scalar previous hs ih =>
    simpa only [List.map_append,List.map_cons,List.map_nil,ih]
  | split previous hl C hC out hLocal ih =>
    simpa only [List.map_append,List.map_cons,List.map_nil,ih]

theorem BlockPrefix_partition {cap n : ℕ} {tape : FairBitTape cap} {p : Controls}
    {horizontal : Bool} {S : Matrix (Fin n) (Fin n) ℂ} {nodes before rest : List BlockNode}
    {initialBit initialEntry bits entries : ℕ} {frames : List FrameData}
    (h : BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames rest bits entries)
    (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n) :
    PositiveNodes (frames.flatMap FrameData.children++rest) ∧
      ((frames.flatMap FrameData.children++rest).map BlockNode.order).sum=n := by
  induction h with
  | initial => exact ⟨hpos,hsum⟩
  | scalar previous hs ih =>
    simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc,List.cons_append,List.nil_append] using ih
  | @split before frames node rest bits entries previous hl C hC out hLocal ih =>
    have hh := refined_partition (frames.flatMap FrameData.children) rest node horizontal out.rank n ih.1 ih.2
    simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc] using hh

theorem BlockPrefix_entryBudget {cap n : ℕ} {tape : FairBitTape cap} {p : Controls}
    {horizontal : Bool} {S : Matrix (Fin n) (Fin n) ℂ} {nodes before rest : List BlockNode}
    {initialBit initialEntry bits entries : ℕ} {frames : List FrameData}
    (h : BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames rest bits entries)
    (hcap : p.entryCap=n^3)
    (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n)
    (hbudget : EntryBudget n nodes initialEntry) :
    EntryBudget n (frames.flatMap FrameData.children++rest) entries := by
  induction h with
  | initial => exact hbudget
  | scalar previous hs ih =>
    simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc,List.cons_append,List.nil_append] using ih
  | @split before frames node rest bits entries previous hl C hC out hLocal ih =>
    have hp := BlockPrefix_partition previous hpos hsum
    have hecap : entries ≤ p.entryCap := by
      rw [hcap]
      exact entryBudget_cap n _ entries hp.1 hp.2 ih
    obtain ⟨he,hb,hcapOut⟩ := localSplitValue_some_counters tape p.b p.newtonCount p.seriesCount
      p.ell p.wordWidth p.entryCap p.magnitude horizontal (node.cell.midpoint horizontal)
      C bits entries out hecap hLocal
    have hh := refined_entryBudget (frames.flatMap FrameData.children) rest node horizontal out.rank
      n entries hp.2 ih
    rw [← he] at hh
    simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using hh

theorem BlockPrefix_bit_entry_relation {cap n : ℕ} {tape : FairBitTape cap} {p : Controls}
    {horizontal : Bool} {S : Matrix (Fin n) (Fin n) ℂ} {nodes before rest : List BlockNode}
    {initialBit initialEntry bits entries : ℕ} {frames : List FrameData}
    (h : BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames rest bits entries)
    (hcap : p.entryCap=n^3)
    (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n)
    (hbudget : EntryBudget n nodes initialEntry) (gridBits : ℕ)
    (hstart : initialBit=2*p.wordWidth*initialEntry+gridBits) :
    bits=2*p.wordWidth*entries+gridBits := by
  induction h with
  | initial => exact hstart
  | scalar previous hs ih => exact ih
  | @split before frames node rest bits entries previous hl C hC out hLocal ih =>
    have hp := BlockPrefix_partition previous hpos hsum
    have hu := BlockPrefix_entryBudget previous hcap hpos hsum hbudget
    have hecap : entries ≤ p.entryCap := by rw [hcap]; exact entryBudget_cap n _ _ hp.1 hp.2 hu
    exact (localSplitValue_some_bit_entry_relation tape p.b p.newtonCount p.seriesCount p.ell
      p.wordWidth p.entryCap gridBits p.magnitude horizontal (node.cell.midpoint horizontal)
      C bits entries out hecap ih hLocal).1

theorem BlockPrefix_packet_reservation {cap n : ℕ} {tape : FairBitTape cap} {p : Controls}
    {horizontal : Bool} {S : Matrix (Fin n) (Fin n) ℂ} {nodes before : List BlockNode}
    {initialBit initialEntry bits entries : ℕ} {frames : List FrameData}
    {node : BlockNode} {rest : List BlockNode}
    (h : BlockPrefix tape p horizontal S nodes initialBit initialEntry before frames (node::rest) bits entries)
    (hcap : p.entryCap=n^3) (hpos : PositiveNodes nodes)
    (hsum : (nodes.map BlockNode.order).sum=n) (hbudget : EntryBudget n nodes initialEntry)
    (rank : Fin (node.order+1)) (hnt : ¬(rank.val=0 ∨ rank.val=node.order)) :
    entries+node.order*rank.val ≤ p.entryCap := by
  have hp := BlockPrefix_partition h hpos hsum
  have hu := BlockPrefix_entryBudget h hcap hpos hsum hbudget
  rw [hcap]
  exact packet_entry_reservation (frames.flatMap FrameData.children) rest node horizontal rank n entries
    hp.1 hp.2 hu hnt
end SchurFormal.SubdivisionValue
