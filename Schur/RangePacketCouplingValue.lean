module
public import Schur.SourceLocalSplit
public import Schur.MatrixEntrySharp
public section
namespace SchurFormal.SubdivisionValue
open RectangularRange
set_option backward.isDefEq.respectTransparency false

theorem rectangularNorm_le_card_mul_entry_bound {m r : ℕ} (hr : r ≤ m)
    (A : Matrix (Fin m) (Fin r) ℂ) (zeta : ℝ) (hzeta : 0 ≤ zeta)
    (hentry : ∀ i j,‖A i j‖ ≤ zeta) : qrRectangularNorm A ≤ (m : ℝ)*zeta := by
  rw [← qrPadToSquare_norm hr A]
  apply spectralNorm_le_card_mul_entry_bound _ zeta hzeta
  intro i j
  unfold qrPadToSquare
  split_ifs with h
  · exact hentry i ⟨j.val,h⟩
  · simpa using hzeta

theorem rangePacketGood_of_entry_coupling {cap m : ℕ} (tape : FairBitTape cap)
    (b J ell width entryCap start used n r : ℕ) (hr : r ≤ m) (hmn : m ≤ n)
    (P : Matrix (Fin m) (Fin m) ℂ) (O Oh : Matrix (Fin m) (Fin r) ℂ)
    (VG zeta t : ℝ) (hzeta : 0 ≤ zeta)
    (hcap : used+m*r ≤ entryCap)
    (hentries : ∀ i j,samplerMatrixEntries tape start b J ell width m r i j=some (Oh i j))
    (hclose : ∀ i j,‖Oh i j-O i j‖ ≤ zeta)
    (hO : qrRectangularNorm O ≤ VG)
    (hLower : ∀ x,t*‖x‖ ≤ ‖rectangularCLM (P*O) x‖) :
    RangePacketGood tape b J ell width entryCap start used n r P VG zeta t := by
  have hsample : samplerMatrixAt tape start used entryCap b J ell width m r=
      some (Oh,start+2*width*(m*r),used+m*r) :=
    (samplerMatrixAt_some_iff tape start used entryCap b J ell width m r Oh _ _).mpr
      ⟨hcap,rfl,rfl,hentries⟩
  refine ⟨O,Oh,_,_,hsample,hO,?_,hLower⟩
  have hc := rectangularNorm_le_card_mul_entry_bound hr (Oh-O) zeta hzeta hclose
  exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hzeta)

theorem rangePacketGood_iff_expected_counters {cap m : ℕ} (tape : FairBitTape cap)
    (b J ell width entryCap start used n r : ℕ)
    (P : Matrix (Fin m) (Fin m) ℂ) (VG zeta t : ℝ) :
    RangePacketGood tape b J ell width entryCap start used n r P VG zeta t ↔
      ∃ O Oh : Matrix (Fin m) (Fin r) ℂ,
        samplerMatrixAt tape start used entryCap b J ell width m r=
          some (Oh,start+2*width*(m*r),used+m*r) ∧
        qrRectangularNorm O ≤ VG ∧ qrRectangularNorm (Oh-O) ≤ (n : ℝ)*zeta ∧
        ∀ x,t*‖x‖ ≤ ‖rectangularCLM (P*O) x‖ := by
  constructor
  · rintro ⟨O,Oh,nextBit,nextEntry,hs,hO,hClose,hLower⟩
    obtain ⟨hc,hb,he,hentries⟩ := (samplerMatrixAt_some_iff tape start used entryCap
      b J ell width m r Oh nextBit nextEntry).mp hs
    refine ⟨O,Oh,?_,hO,hClose,hLower⟩
    simpa only [hb,he] using hs
  · rintro ⟨O,Oh,hs,hO,hClose,hLower⟩
    exact ⟨O,Oh,_,_,hs,hO,hClose,hLower⟩
end SchurFormal.SubdivisionValue
