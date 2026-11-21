module
public import Schur.RequestedGatedPackets
public import Schur.RequestedLevelInvariant
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ExplicitSchedule ControlGrowth CellSubdivision
set_option backward.isDefEq.respectTransparency false

theorem requested_level_invariant_gated {cap n : ℕ} (tape : FairBitTape cap)
    (kd kp b : ℕ) (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (V0 : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam0 : Fin n→ℂ)
    (alphaX alphaY : ℝ) (k : ℕ) (s : State n)
    (hinv : SubdivisionInvariant (similarDiagonal V0 lam0) lam0 (rootCell alphaX alphaY)
      ((2 : ℝ)^20*(n : ℝ)^6*roundingUnit b) (requestParameters n kd kp).d
      (requestParameters n kd kp).eta k s)
    (hk : k < (requestParameters n kd kp).D)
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
    (hPackets : GatedRangePackets tape (requestedSubdivisionControls n kd kp b)
      (levelHorizontal k) s.S s.nodes s.usedBits s.usedEntries
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s) :
    ∃ next : State n,
      levelValue tape (requestedSubdivisionControls n kd kp b) (levelHorizontal k) s=some next ∧
      SubdivisionInvariant (similarDiagonal V0 lam0) lam0 (rootCell alphaX alphaY)
        ((2 : ℝ)^20*(n : ℝ)^6*roundingUnit b) (requestParameters n kd kp).d
        (requestParameters n kd kp).eta (k+1) next := by
  let c := requestedSubdivisionControls n kd kp b
  let p := requestParameters n kd kp
  have hDomain := requested_invariant_domain kd kp b hv hb _ lam0 _ k s hinv hk.le hM0
  obtain ⟨V,lam,hDiag,hV,hlam,hMatch,hGap⟩ :=
    requested_invariant_spectral_data kd kp b hv hb V0 lam0 _ k s hinv hk.le hV0 hgap0
  have hmask : maskedValue s.nodes (similarDiagonal V lam)=similarDiagonal V lam := by
    rw [← hDiag]; exact hinv.masked
  have hCells : PartitionSpectralCells (similarDiagonal V lam) s.nodes lam0 p.eta := by
    rw [← hDiag]; exact hinv.cells
  have hGated : GatedRangePackets tape c (levelHorizontal k) (similarDiagonal V lam)
      s.nodes s.usedBits s.usedEntries p.zeta p.s := by rw [← hDiag]; exact hPackets
  have hStrong := requested_gated_packets_reachable tape kd kp b hv hb V lam lam0
    s.nodes s.usedBits s.usedEntries hinv.positive hinv.total hinv.entries alphaX alphaY k hx hy hk
    hmask hV hlam hGap hgap0 hMatch hCells hinv.depth hgrid
    (by rw [← hDiag]; exact hDomain.1.le) hGated
  have hStrong' : ReachableRangePackets tape c (levelHorizontal k) s.S s.nodes s.usedBits s.usedEntries
      p.zeta p.s := by rw [hDiag]; exact hStrong
  exact requested_level_invariant tape kd kp b hv hb V0 lam0 alphaX alphaY k s hinv hk hM0
    hV0 hgap0 hx hy hgrid hStrong'
end SchurFormal.SubdivisionValue
