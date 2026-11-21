module
public import Schur.LocalSplitCounters
public import Schur.SubdivisionPartition
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

@[expose] def CounterShape {n : ℕ} (p : Controls) (gridBits : ℕ) (s : State n) : Prop :=
  s.usedBits=2*p.wordWidth*s.usedEntries+gridBits ∧ s.usedEntries≤p.entryCap

theorem processBlocks_some_counters {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ) (nodes : List BlockNode)
    (offset start used gridBits : ℕ) (result : List FrameData × ℕ × ℕ)
    (hused : used≤p.entryCap) (hstart : start=2*p.wordWidth*used+gridBits)
    (h : processBlocks tape p horizontal S nodes offset start used=some result) :
    result.2.1=2*p.wordWidth*result.2.2+gridBits ∧ result.2.2≤p.entryCap := by
  induction nodes generalizing offset start used result with
  | nil =>
    rw [processBlocks] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst result
      exact ⟨hstart,hused⟩
  | cons node rest ih =>
    by_cases hn0 : node.order=0
    · simp only [processBlocks,ite_eq_left hn0] at h
      cases h
    · rw [processBlocks,ite_eq_right hn0] at h
      by_cases hn1 : node.order=1
      · rw [ite_eq_left hn1] at h
        simp only [optionDo_some_iff,Option.some.injEq] at h
        obtain ⟨tail,hTail,hout⟩ := h
        subst result
        exact ih (offset:=offset+node.order) (start:=start) (used:=used) (result:=tail) hused hstart hTail
      · rw [ite_eq_right hn1] at h
        simp only [optionDo_some_iff,Option.some.injEq] at h
        obtain ⟨C,hC,localResult,hLocal,tail,hTail,hout⟩ := h
        subst result
        obtain ⟨hbits,hentry⟩ := localSplitValue_some_bit_entry_relation tape p.b p.newtonCount
          p.seriesCount p.ell p.wordWidth p.entryCap gridBits p.magnitude horizontal
          (node.cell.midpoint horizontal) C start used localResult hused hstart hLocal
        exact ih (offset:=offset+node.order) (start:=localResult.nextBit)
          (used:=localResult.nextEntry) (result:=tail) hentry hbits hTail

theorem levelValue_some_counters {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (horizontal : Bool) (gridBits : ℕ) (s t : State n) (hs : CounterShape p gridBits s)
    (h : levelValue tape p horizontal s=some t) : CounterShape p gridBits t := by
  simp only [levelValue,optionDo_some_iff,Option.some.injEq] at h
  obtain ⟨work,hw,Y,hY,Q,hQ,left,hleft,raw,hraw,hout⟩ := h
  subst t
  exact processBlocks_some_counters tape p horizontal s.S s.nodes 0 s.usedBits s.usedEntries
    gridBits work hs.2 hs.1 hw

theorem iterateLevels_some_counters {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (fuel level gridBits : ℕ) (s t : State n) (hs : CounterShape p gridBits s)
    (h : iterateLevels tape p fuel level s=some t) : CounterShape p gridBits t := by
  induction fuel generalizing level s t with
  | zero =>
    rw [iterateLevels] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst t
      exact hs
  | succ fuel ih =>
    rw [iterateLevels] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst t
      exact hs
    · simp only [optionDo_some_iff] at h
      obtain ⟨next,hn,ht⟩ := h
      exact ih (level+1) next t (levelValue_some_counters tape p _ gridBits s next hs hn) ht

theorem runSubdivision_some_counters {cap n : ℕ} (tape : FairBitTape cap) (p : Controls) (D gridBits : ℕ)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (alphaX alphaY : ℝ) (start used : ℕ) (t : State n)
    (hused : used≤p.entryCap) (hstart : start=2*p.wordWidth*used+gridBits)
    (h : runSubdivision tape p D M0 alphaX alphaY start used=some t) :
    CounterShape p gridBits t ∧ t.usedBits≤2*p.wordWidth*p.entryCap+gridBits := by
  have hs : CounterShape p gridBits (initialState M0 alphaX alphaY start used) := ⟨hstart,hused⟩
  have ht := iterateLevels_some_counters tape p D 0 gridBits _ t hs h
  refine ⟨ht,?_⟩
  rw [ht.1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (2*p.wordWidth) ht.2) gridBits
end SchurFormal.SubdivisionValue
