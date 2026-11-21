module
public import Schur.LocalSplitExecution
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

@[expose] def localDraws (m : ℕ) (rank : Fin (m+1)) : ℕ :=
  if rank.val=0 ∨ rank.val=m then 0 else m*rank.val

theorem localDraws_le_square (m : ℕ) (rank : Fin (m+1)) : localDraws m rank≤m^2 := by
  unfold localDraws
  split_ifs
  · positivity
  · have hr : rank.val≤m := Nat.le_of_lt_succ rank.isLt
    nlinarith [Nat.mul_le_mul_left m hr]

theorem local_range_weight (m : ℕ) (rank : Fin (m+1))
    (h : ¬(rank.val=0 ∨ rank.val=m)) : rank.val^2≤localDraws m rank := by
  rw [localDraws,ite_eq_right h]
  have hr : rank.val≤m := Nat.le_of_lt_succ rank.isLt
  nlinarith [Nat.mul_le_mul_right rank.val hr]

theorem localSplitValue_some_counters {cap m : ℕ} (tape : FairBitTape cap)
    (b N J ell width entryCap : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (start used : ℕ) (out : LocalSplitResult m)
    (hused : used≤entryCap)
    (h : localSplitValue tape b N J ell width entryCap R horizontal cut C start used=some out) :
    out.nextEntry=used+localDraws m out.rank ∧
      out.nextBit=start+2*width*localDraws m out.rank ∧ out.nextEntry≤entryCap := by
  simp only [localSplitValue,optionDo_some_iff] at h
  obtain ⟨Y,hY,Pt,hPt,r,hRank,hbody⟩ := h
  split_ifs at hbody with hr htrivial
  · have he := Option.some.inj hbody
    subst out
    simp [localDraws,htrivial,hused]
  · simp only [optionDo_some_iff,Option.some.injEq] at hbody
    obtain ⟨sample,hSample,Oh,hOh,A,hA,qr,hQR,Z,hZ,T,hT,hout⟩ := hbody
    subst out
    have hs : samplerMatrixAt tape start used entryCap b J ell width m r=
        some (sample.1,sample.2.1,sample.2.2) := by simpa using hSample
    obtain ⟨hcap,hbits,hentries,hdata⟩ :=
      (samplerMatrixAt_some_iff tape start used entryCap b J ell width m r
        sample.1 sample.2.1 sample.2.2).mp hs
    simp only [localDraws,ite_eq_right htrivial]
    exact ⟨hentries,hbits,by omega⟩

theorem localSplitValue_some_bit_entry_relation {cap m : ℕ} (tape : FairBitTape cap)
    (b N J ell width entryCap gridBits : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (start used : ℕ) (out : LocalSplitResult m)
    (hused : used≤entryCap) (hstart : start=2*width*used+gridBits)
    (h : localSplitValue tape b N J ell width entryCap R horizontal cut C start used=some out) :
    out.nextBit=2*width*out.nextEntry+gridBits ∧ out.nextEntry≤entryCap := by
  obtain ⟨he,hb,hcap⟩ := localSplitValue_some_counters tape b N J ell width entryCap
    R horizontal cut C start used out hused h
  refine ⟨?_,hcap⟩
  rw [he,hb,hstart]
  ring


theorem reserved_packet_bit_fit (start used entryCap gridBits width m r cap : ℕ)
    (hstart : start=2*width*used+gridBits) (hreserve : used+m*r≤entryCap)
    (hcap : 2*width*entryCap+gridBits≤cap) :
    start+2*width*(m*r)≤cap := by
  calc
    _ = 2*width*(used+m*r)+gridBits := by rw [hstart]; ring
    _ ≤ 2*width*entryCap+gridBits :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (2*width) hreserve) gridBits
    _ ≤ cap := hcap
end SchurFormal.SubdivisionValue
