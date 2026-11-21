module
public import Schur.MainCertifiedInitial
public import Schur.RequestedInvariantGatedCorrectness
public section
namespace SchurFormal.MainProof
open MainVM ExplicitSchedule ControlGrowth Gaussian RandomWordVM SubdivisionValue MatrixNewton
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536

@[expose] noncomputable def mainInitialMatrix {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap):Matrix (Fin n) (Fin n) ℂ:=
  let p:=requestParameters n kd kp
  formationInput (requestedPrecision n kd kp) p.gamma A
    (initialSampleMatrix n (requestedPrecision n kd kp) p.J p.ell p.mU
      (segmentTape tape 0 ((n*n)*(p.mU+p.mU))))

@[expose] noncomputable def mainSourceInitial {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap):State n:=
  SubdivisionValue.initialState (mainInitialMatrix A kd kp tape)
    (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
    (mainInitialBits n kd kp+2*(requestParameters n kd kp).mG) (n*n)

@[expose] noncomputable def mainSourceInvariant {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap):ℕ→State n→Prop:=
  let p:=requestParameters n kd kp
  fun k state=>SubdivisionInvariant (mainInitialMatrix A kd kp tape) (mainInitialEigenvalues A kd kp tape)
    (CellSubdivision.rootCell (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp))
    ((2:ℝ)^20*(n:ℝ)^6*roundingUnit (requestedPrecision n kd kp)) p.d p.eta k state

theorem main_source_correct_of_gated_packets {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (hv:Valid n kd kp)
    (hA:spectralNorm A≤1) (tape:FairBitTape cap)
    (initialGood:¬mainInitialBad A kd kp tape) (gridGood:¬mainGridBad A kd kp tape)
    (packets:GoodInvariantGatedPackets tape
      (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (requestParameters n kd kp).D (mainSourceInitial A kd kp tape)
      (mainSourceInvariant A kd kp tape) (requestParameters n kd kp).zeta (requestParameters n kd kp).s):
    ∃final:State n,runSubdivision tape
      (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (requestParameters n kd kp).D (mainInitialMatrix A kd kp tape)
      (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
      (mainInitialBits n kd kp+2*(requestParameters n kd kp).mG) (n*n)=some final ∧
      (∀i j:Fin n,j.val < i.val → final.S i j=0) ∧
      spectralNorm (A-final.Q*final.S*final.Q.conjTranspose)<(requestParameters n kd kp).delta ∧
      spectralNorm (final.Q.conjTranspose*final.Q-1)<(requestParameters n kd kp).delta:=by
  let p:=requestParameters n kd kp
  let b:=requestedPrecision n kd kp
  let bits:=segmentTape tape 0 ((n*n)*(p.mU+p.mU))
  have hw:=main_initial_witness_of_good A kd kp tape initialGood
  obtain ⟨cert,values⟩:=initial_eigenvalues_certified n kd kp b hv le_rfl A hA bits hw
  have form:mainInitialMatrix A kd kp tape=similarDiagonal cert.basis cert.values:=cert.formation
  have spectrum:cert.values=mainInitialEigenvalues A kd kp tape:=values
  have grid:=main_good_grid_geometry A kd kp hv tape gridGood
  have margin:∀i (k:ℤ),p.eta≤|(cert.values i).re-
      (mainInitialAlpha tape n kd kp+(8/(2:ℝ)^p.H)*(k:ℝ))| ∧
      p.eta≤|(cert.values i).im-(mainInitialBeta tape n kd kp+(8/(2:ℝ)^p.H)*(k:ℝ))|:=by
    rw [spectrum]
    exact grid.2.2
  dsimp only [mainSourceInitial,mainSourceInvariant] at packets
  simp only [form,←spectrum] at packets
  have result:=requested_subdivision_joint_errors_invariant_gated tape kd kp b hv le_rfl A
    cert.basis cert.values (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
    (mainInitialBits n kd kp+2*p.mG) (n*n) (by simp only [pow_two,le_refl])
    cert.norm cert.error cert.condition cert.gap grid.1 grid.2.1 margin packets
  simpa only [←form] using result

end SchurFormal.MainProof
