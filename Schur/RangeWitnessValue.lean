module
public import Schur.GaussianPacketValue
public import Schur.SamplerPacketIndex
public section
namespace SchurFormal.SubdivisionValue
open Gaussian RandomWordVM RectangularRange
set_option backward.isDefEq.respectTransparency false

theorem rangeSampleWitness_to_value {cap n m r : ℕ} (tape : FairBitTape cap)
    (b J ell width entryCap start used : ℕ) (hr : r ≤ m) (hmn : m ≤ n)
    (P : Matrix (Fin m) (Fin m) ℂ) (VG zeta t : ℝ) (hzeta : 0 ≤ zeta)
    (hVG : (n : ℝ)*(Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) ≤ VG)
    (hcap : used+m*r ≤ entryCap)
    (hw : RangeSampleWitness m r b J ell width
      (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) P) zeta t
      (segmentTape tape start ((m*r)*(width+width)))) :
    RangePacketGood tape b J ell width entryCap start used n r P VG zeta t := by
  classical
  obtain ⟨cols,hs,he,hLower⟩ := rangeWitness_columnMatrix_lower P zeta t _ hw
  let Oh : Matrix (Fin m) (Fin r) ℂ :=
    fun i j => Classical.choose (hs (finProdFinEquiv (i,j)))
  have hentries (i : Fin m) (j : Fin r) :
      samplerMatrixEntries tape start b J ell width m r i j=some (Oh i j) := by
    rw [samplerMatrixEntries_eq_array]
    exact (Classical.choose_spec (hs (finProdFinEquiv (i,j)))).1
  have hclose (i : Fin m) (j : Fin r) :
      ‖Oh i j-columnMatrix cols i j‖ ≤ zeta := by
    have hcolumn : columnEntryArrayEquiv m r cols (finProdFinEquiv (i,j))=(cols j).ofLp i := by
      change (cols (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2).ofLp
        (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1=(cols j).ofLp i
      rw [Equiv.symm_apply_apply]
    calc
      ‖Oh i j-columnMatrix cols i j‖ =
          ‖Oh i j-columnEntryArrayEquiv m r cols (finProdFinEquiv (i,j))‖ :=
        congrArg (fun z : ℂ => ‖Oh i j-z‖) hcolumn.symm
      _ ≤ zeta := (Classical.choose_spec (hs (finProdFinEquiv (i,j)))).2
  have hO : qrRectangularNorm (columnMatrix cols) ≤ VG := by
    calc
      _ ≤ (m : ℝ)*(Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) :=
        rectangularNorm_le_card_mul_entry_bound hr _ _ (Nat.cast_nonneg _) he
      _ ≤ (n : ℝ)*(Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Nat.cast_nonneg _)
      _ ≤ VG := hVG
  exact rangePacketGood_of_entry_coupling tape b J ell width entryCap start used n r hr hmn
    P (columnMatrix cols) Oh VG zeta t hzeta hcap hentries hclose hO hLower
end SchurFormal.SubdivisionValue
