module
public import Schur.RequestedGatedCorrectness
public import Schur.RequestedScalarDepth
public import Schur.SubdivisionLevelPrefixes
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ExplicitSchedule ControlGrowth CellSubdivision
set_option backward.isDefEq.respectTransparency false

@[expose] def GoodInvariantGatedPackets {cap n : ℕ} (tape : FairBitTape cap)
    (c : Controls) (D : ℕ) (initial : State n) (Inv : ℕ→State n→Prop) (zeta t : ℝ) : Prop :=
  ∀ k s,LevelPrefix tape c initial k s → k < D → Inv k s → allScalar s.nodes=false →
    GatedRangePackets tape c (levelHorizontal k) s.S s.nodes s.usedBits s.usedEntries zeta t

theorem requested_subdivision_complete_invariant_gated {cap n : ℕ} (tape : FairBitTape cap)
    (kd kp b : ℕ) (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (V0 : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam0 : Fin n→ℂ)
    (alphaX alphaY : ℝ) (start used : ℕ) (hused : used ≤ n^2)
    (hM0 : spectralNorm (similarDiagonal V0 lam0) ≤ 3/2)
    (hV0 : spectralNorm (V0 : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V0 : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ (requestParameters n kd kp).K0)
    (hgap0 : ∀ i j,i≠j → (requestParameters n kd kp).g0 ≤ ‖lam0 i-lam0 j‖)
    (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1)
    (hgrid : ∀ i (j : ℤ),
      (requestParameters n kd kp).eta ≤ |(lam0 i).re-(alphaX+
        (8/(2:ℝ)^(requestParameters n kd kp).H)*(j : ℝ))| ∧
      (requestParameters n kd kp).eta ≤ |(lam0 i).im-(alphaY+
        (8/(2:ℝ)^(requestParameters n kd kp).H)*(j : ℝ))|)
    (hPackets : GoodInvariantGatedPackets tape (requestedSubdivisionControls n kd kp b)
      (requestParameters n kd kp).D
      (initialState (similarDiagonal V0 lam0) alphaX alphaY start used)
      (fun k s => SubdivisionInvariant (similarDiagonal V0 lam0) lam0 (rootCell alphaX alphaY)
        ((2 : ℝ)^20*(n : ℝ)^6*roundingUnit b) (requestParameters n kd kp).d
        (requestParameters n kd kp).eta k s)
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s) :
    let p := requestParameters n kd kp
    let c := requestedSubdivisionControls n kd kp b
    let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
    ∃ k : ℕ,∃ final : State n,
      k ≤ p.D ∧ runSubdivision tape c p.D (similarDiagonal V0 lam0) alphaX alphaY start used=some final ∧
      SubdivisionInvariant (similarDiagonal V0 lam0) lam0 (rootCell alphaX alphaY) q p.d p.eta k final ∧
      LevelPrefix tape c (initialState (similarDiagonal V0 lam0) alphaX alphaY start used) k final ∧
      allScalar final.nodes=true := by
  let p := requestParameters n kd kp
  let c := requestedSubdivisionControls n kd kp b
  let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
  let initial := initialState (similarDiagonal V0 lam0) alphaX alphaY start used
  let Inv := fun k s => SubdivisionInvariant (similarDiagonal V0 lam0) lam0 (rootCell alphaX alphaY)
    q p.d p.eta k s
  have hInitial : Inv 0 initial := initialState_invariant (by have hn := hv.1; omega)
    (similarDiagonal V0 lam0) lam0 q p.d p.eta alphaX alphaY start used hx hy
    (initial_labels_norm_bound V0 lam0 hM0) hused
  apply iterateLevels_complete tape c initial p.D Inv
  · intro k s hk hinv hp hs
    exact requested_level_invariant_gated tape kd kp b hv hb V0 lam0 alphaX alphaY k s hinv hk
      hM0 hV0 hgap0 hx hy hgrid (hPackets k s hp hk hinv hs)
  · intro s hinv
    exact requested_invariant_scalar kd kp b hv hb V0 lam0 alphaX alphaY s hinv hV0 hgap0
  · exact hInitial

theorem requested_subdivision_joint_errors_invariant_gated {cap n : ℕ} (tape : FairBitTape cap)
    (kd kp b : ℕ) (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (V0 : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam0 : Fin n→ℂ)
    (alphaX alphaY : ℝ) (start used : ℕ) (hused : used ≤ n^2)
    (hM0 : spectralNorm (similarDiagonal V0 lam0) ≤ 3/2)
    (hA : spectralNorm (A-similarDiagonal V0 lam0) ≤ (requestParameters n kd kp).delta/3)
    (hV0 : spectralNorm (V0 : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V0 : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ (requestParameters n kd kp).K0)
    (hgap0 : ∀ i j,i≠j → (requestParameters n kd kp).g0 ≤ ‖lam0 i-lam0 j‖)
    (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1)
    (hgrid : ∀ i (j : ℤ),
      (requestParameters n kd kp).eta ≤ |(lam0 i).re-(alphaX+
        (8/(2:ℝ)^(requestParameters n kd kp).H)*(j : ℝ))| ∧
      (requestParameters n kd kp).eta ≤ |(lam0 i).im-(alphaY+
        (8/(2:ℝ)^(requestParameters n kd kp).H)*(j : ℝ))|)
    (hPackets : GoodInvariantGatedPackets tape (requestedSubdivisionControls n kd kp b)
      (requestParameters n kd kp).D
      (initialState (similarDiagonal V0 lam0) alphaX alphaY start used)
      (fun k s => SubdivisionInvariant (similarDiagonal V0 lam0) lam0 (rootCell alphaX alphaY)
        ((2 : ℝ)^20*(n : ℝ)^6*roundingUnit b) (requestParameters n kd kp).d
        (requestParameters n kd kp).eta k s)
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s) :
    ∃ final : State n,
      runSubdivision tape (requestedSubdivisionControls n kd kp b) (requestParameters n kd kp).D
        (similarDiagonal V0 lam0) alphaX alphaY start used=some final ∧
      (∀ i j : Fin n,j.val < i.val → final.S i j=0) ∧
      spectralNorm (A-final.Q*final.S*final.Q.conjTranspose) < (requestParameters n kd kp).delta ∧
      spectralNorm (final.Q.conjTranspose*final.Q-1) < (requestParameters n kd kp).delta := by
  let p := requestParameters n kd kp
  let c := requestedSubdivisionControls n kd kp b
  let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
  obtain ⟨k,final,hk,hRun,hInv,hPrefix,hScalar⟩ := requested_subdivision_complete_invariant_gated
    tape kd kp b hv hb V0 lam0 alphaX alphaY start used hused hM0 hV0 hgap0 hx hy hgrid hPackets
  have geom := requested_global_geometry n kd kp b hv hb
  have dom := valid_parameters_domain n kd kp hv
  have bud := requestedSubdivisionControls_budgets n kd kp n b hv hv.1 le_rfl hb
  have hErrors := numericState_terminal_errors hv.1 A (similarDiagonal V0 lam0) q p.d p.delta
    k p.D final hInv.numeric bud.hq bud.hd dom.tolerance_positive
    (dyadicValue_lt_half kd hv.2.1) hk hM0
    (geom.level_sum.trans geom.global_tolerance) geom.total_rounding hA
  exact ⟨final,hRun,runSubdivision_some_upperTriangular tape c p.D _ alphaX alphaY start used final hRun,
    hErrors.1,hErrors.2⟩
end SchurFormal.SubdivisionValue
