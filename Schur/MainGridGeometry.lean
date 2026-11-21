module
public import Schur.MainGridProbability
public import Schur.MainInitialSpectrum
public import Schur.GridOffsetsRefinement
public import Schur.RequestGlobalGeometry
public section
namespace SchurFormal.MainProof
open ExplicitSchedule ControlGrowth RandomWordVM GridOffsetsVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem requested_grid_step_le_one (n kd kp:ℕ) (hv:Valid n kd kp):
    (requestParameters n kd kp).gridStep≤1:=by
  let p:=requestParameters n kd kp
  have gamma1:p.gamma≤1:=(amplitude_domain n hv.1 (dyadicValue kd) (dyadicValue kp)
    (by unfold dyadicValue;positivity) (dyadicValue_lt_half kd hv.2.1)).2
  have beta1:p.beta≤1:=by
    change dyadicValue kp/8≤1
    have hh:=dyadicValue_le_one kp
    linarith
  have hr:p.r≤1:=(confidenceGap_domain n hv.1 p.gamma p.beta
    (gamma_positive n kd kp hv) gamma1 (beta_positive n kd kp) beta1).2
  have hg:=gridStep_budget p.r (gap_positive n kd kp)
  change p.gridStep≤(p.r/2)/4 at hg
  linarith

theorem requested_grid_packet_geometry {cap n:ℕ} (tape:FairBitTape cap)
    (kd kp:ℕ) (hv:Valid n kd kp) (first:ℕ) (points:Fin n→ℂ)
    (good:gridPairOfBits (requestParameters n kd kp).mG
      (segmentTape tape first ((requestParameters n kd kp).mG+(requestParameters n kd kp).mG))∉
        gridBadOffsets points (requestParameters n kd kp).gridStep
          (requestParameters n kd kp).eta (2^(requestParameters n kd kp).mG)):
    let p:=requestParameters n kd kp
    let alpha:=8*(2:ℝ)^(-(p.H:ℤ))*((readWord tape first p.mG:ℝ)/(2:ℝ)^p.mG)
    let beta:=8*(2:ℝ)^(-(p.H:ℤ))*((readWord tape (first+p.mG) p.mG:ℝ)/(2:ℝ)^p.mG)
    |alpha|≤1 ∧ |beta|≤1 ∧ ∀i (k:ℤ),
      p.eta≤|(points i).re-(alpha+(8/(2:ℝ)^p.H)*(k:ℝ))| ∧
      p.eta≤|(points i).im-(beta+(8/(2:ℝ)^p.H)*(k:ℝ))|:=by
  let p:=requestParameters n kd kp
  let packet:=gridPairOfBits p.mG (segmentTape tape first (p.mG+p.mG))
  have margin:=grid_packet_avoids_all_lines points p.gridStep p.eta packet good
  have step0:0≤p.gridStep:=by
    change 0≤8*dyadicValue p.H
    unfold dyadicValue
    positivity
  have step1:p.gridStep≤1:=requested_grid_step_le_one n kd kp hv
  have hx:=finite_grid_offset_abs_le_one p.gridStep step0 step1 packet.1
  have hy:=finite_grid_offset_abs_le_one p.gridStep step0 step1 packet.2
  have hpair:packet=(wordOfBits (segmentTape tape first p.mG),
      wordOfBits (segmentTape tape (first+p.mG) p.mG)):=grid_pair_of_segment tape first p.mG
  have firstValue:packet.1.val=readWord tape first p.mG:=by
    rw [hpair]
    exact segment_word tape first p.mG
  have secondValue:packet.2.val=readWord tape (first+p.mG) p.mG:=by
    rw [hpair]
    exact segment_word tape (first+p.mG) p.mG
  have hstep:p.gridStep=8/(2:ℝ)^p.H:=by
    change 8*(2:ℝ)^(-(p.H:ℤ))=8/(2:ℝ)^p.H
    rw [zpow_neg,zpow_natCast,div_eq_mul_inv]
  dsimp only
  have hden:((2^p.mG:ℕ):ℝ)=(2:ℝ)^p.mG:=by norm_cast
  simp only [firstValue,secondValue,hden] at hx hy margin
  refine ⟨hx,hy,?_⟩
  intro i k
  simpa only [hstep,zpow_neg,zpow_natCast,div_eq_mul_inv] using margin i k

end SchurFormal.MainProof
