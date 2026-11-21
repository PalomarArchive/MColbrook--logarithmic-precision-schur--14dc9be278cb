module
public import Schur.MainInitialRun
public import Schur.MainInitialSpectrum
public import Schur.MainGridGeometry
public import Schur.MainAdaptiveRangeProbability
public section
namespace SchurFormal.MainProof
open MainVM ExplicitSchedule ControlGrowth RandomWordVM Gaussian AdaptiveHistory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

theorem initial_bit_count (n kd kp:ℕ):
    (n*n)*((requestParameters n kd kp).mU+(requestParameters n kd kp).mU)=mainInitialBits n kd kp:=by
  dsimp only [mainInitialBits]
  ring

theorem initial_segment_of_prefix {cap count first:ℕ} (tape:FairBitTape cap)
    (hfit:count≤first):segmentTape (segmentTape tape 0 first) 0 count=segmentTape tape 0 count:=by
  funext i
  have hi:i.val<first:=i.isLt.trans_le hfit
  simp only [segmentTape,Nat.zero_add,tapeBit,hi,dif_pos]

@[expose] noncomputable def mainInitialEigenvalues {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap):Fin n→ℂ:=
  let p:=requestParameters n kd kp
  initialEigenvalues n kd kp (requestedPrecision n kd kp) A
    (segmentTape tape 0 ((n*n)*(p.mU+p.mU)))

@[expose] noncomputable def mainGridPoints {n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ):FairBitTape (mainInitialBits n kd kp)→Fin n→ℂ:=
  fun bits=>mainInitialEigenvalues A kd kp bits

@[expose] noncomputable def mainInitialBad {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap):Prop:=
  let p:=requestParameters n kd kp
  ¬InitialSampleWitness n (requestedPrecision n kd kp) p.J p.ell p.mU A p.gamma p.zeta p.t p.r
    (segmentTape tape 0 ((n*n)*(p.mU+p.mU)))

@[expose] noncomputable def mainGridBad {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap):Prop:=
  let p:=requestParameters n kd kp
  prefixGridBad (mainGridPoints A kd kp) p.gridStep p.eta p.mG tape

@[expose] noncomputable def mainRangeBad {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp limit:ℕ) (tape:FairBitTape cap):Prop:=
  let p:=requestParameters n kd kp
  ∃i:Fin limit,rangeRequestFailure (requestedPrecision n kd kp) p.ell p.mU p.zeta p.s
    (execution mainProgram A kd kp tape i.val).usedBits
    (mainRangeRequest (execution mainProgram A kd kp tape i.val)) tape

theorem main_grid_points_prefix {cap n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ)
    (kd kp:ℕ) (tape:FairBitTape cap):
    mainGridPoints A kd kp (segmentTape tape 0 (mainInitialBits n kd kp))=
      mainInitialEigenvalues A kd kp tape:=by
  dsimp only [mainGridPoints,mainInitialEigenvalues]
  rw [initial_segment_of_prefix tape (initial_bit_count n kd kp).le]

theorem main_initial_bad_probability {cap n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ)
    (kd kp:ℕ) (hv:Valid n kd kp) (hA:spectralNorm A≤1)
    (hfit:mainInitialBits n kd kp+2*(requestParameters n kd kp).mG≤cap):
    uniformFiniteProbability (mainInitialBad (cap:=cap) A kd kp)≤
      5*(requestParameters n kd kp).beta+6*(n:ℝ)^2*dyadicValue (requestParameters n kd kp).ell:=by
  have room:(n*n)*((requestParameters n kd kp).mU+(requestParameters n kd kp).mU)≤cap:=by
    rw [initial_bit_count]
    omega
  exact requested_full_initial_failure_probability kd kp (requestedPrecision n kd kp)
    hv le_rfl A hA room

theorem main_grid_bad_probability {cap n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ)
    (kd kp:ℕ) (hv:Valid n kd kp)
    (hfit:mainInitialBits n kd kp+2*(requestParameters n kd kp).mG≤cap):
    uniformFiniteProbability (mainGridBad (cap:=cap) A kd kp)≤
      4*(n:ℝ)*(requestParameters n kd kp).eta/(requestParameters n kd kp).gridStep+
        4*(n:ℝ)/(2:ℝ)^(requestParameters n kd kp).mG:=by
  exact requested_full_grid_failure_probability (mainGridPoints A kd kp) kd kp hv (by omega)

theorem main_good_grid_geometry {cap n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ)
    (kd kp:ℕ) (hv:Valid n kd kp) (tape:FairBitTape cap) (good:¬mainGridBad A kd kp tape):
    |mainInitialAlpha tape n kd kp|≤1 ∧ |mainInitialBeta tape n kd kp|≤1 ∧
      ∀i (k:ℤ),(requestParameters n kd kp).eta≤
        |(mainInitialEigenvalues A kd kp tape i).re-
          (mainInitialAlpha tape n kd kp+(8/(2:ℝ)^(requestParameters n kd kp).H)*(k:ℝ))| ∧
        (requestParameters n kd kp).eta≤
        |(mainInitialEigenvalues A kd kp tape i).im-
          (mainInitialBeta tape n kd kp+(8/(2:ℝ)^(requestParameters n kd kp).H)*(k:ℝ))|:=by
  change gridPairOfBits (requestParameters n kd kp).mG
      (segmentTape tape (mainInitialBits n kd kp)
        ((requestParameters n kd kp).mG+(requestParameters n kd kp).mG))∉
    gridBadOffsets (mainGridPoints A kd kp (segmentTape tape 0 (mainInitialBits n kd kp)))
      (requestParameters n kd kp).gridStep (requestParameters n kd kp).eta
      (2^(requestParameters n kd kp).mG) at good
  rw [main_grid_points_prefix] at good
  exact requested_grid_packet_geometry tape kd kp hv (mainInitialBits n kd kp)
    (mainInitialEigenvalues A kd kp tape) good

end SchurFormal.MainProof
