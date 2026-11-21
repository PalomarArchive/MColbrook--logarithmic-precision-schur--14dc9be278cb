module
public import Schur.RequestedInvariantData
public section
open scoped Matrix Matrix.Norms.L2Operator
namespace SchurFormal.SubdivisionValue
open MatrixNewton ExplicitSchedule ControlGrowth CellSubdivision
set_option backward.isDefEq.respectTransparency false

theorem requested_invariant_scalar {n : ℕ} (kd kp b : ℕ)
    (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (V0 : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam0 : Fin n→ℂ)
    (alphaX alphaY : ℝ) (s : State n)
    (hinv : SubdivisionInvariant (similarDiagonal V0 lam0) lam0 (rootCell alphaX alphaY)
      ((2 : ℝ)^20*(n : ℝ)^6*roundingUnit b) (requestParameters n kd kp).d
      (requestParameters n kd kp).eta (requestParameters n kd kp).D s)
    (hV0 : spectralNorm (V0 : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V0 : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ (requestParameters n kd kp).K0)
    (hgap0 : ∀ i j,i≠j → (requestParameters n kd kp).g0 ≤ ‖lam0 i-lam0 j‖) :
    allScalar s.nodes=true := by
  let p := requestParameters n kd kp
  have geom := requested_global_geometry n kd kp b hv hb
  obtain ⟨V,lam,hDiag,hV,hlam,hMatch,hGap⟩ :=
    requested_invariant_spectral_data kd kp b hv hb V0 lam0 _ p.D s hinv le_rfl hV0 hgap0
  have hK0 : 1 ≤ p.K0 := by
    change 1 ≤ 3*p.t
    have ht : 1 ≤ p.t := dyadicRootUp_ge_one _ _
    linarith
  have hg : 0 < p.g0 := by change 0 < p.r/2; exact div_pos (gap_positive n kd kp) (by norm_num)
  have hmask : maskedValue s.nodes (similarDiagonal V lam)=similarDiagonal V lam := by
    rw [← hDiag]; exact hinv.masked
  have hCells : PartitionSpectralCells (similarDiagonal V lam) s.nodes lam0 p.eta := by
    rw [← hDiag]; exact hinv.cells
  have hDepth : CellDepth (rootCell alphaX alphaY) (2*p.H) s.nodes := by
    rw [← geom.rounds]
    exact hinv.depth
  have hstep : p.gridStep=8/(2:ℝ)^p.H := by
    change 8*(2:ℝ)^(-(p.H : ℤ))=_
    rw [zpow_neg,zpow_natCast,div_eq_mul_inv]
  exact partitionSpectralCells_force_scalar (by have hn := hv.1; omega) s.nodes
    hinv.positive hinv.total V lam lam0 hmask p.K0 p.g0 p.eta alphaX alphaY hK0 hg hV hlam
    hGap hgap0 hMatch hCells p.H hDepth (by rw [← hstep]; exact geom.grid_gap)

theorem initial_labels_norm_bound {n : ℕ}
    (V0 : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam0 : Fin n→ℂ)
    (hM0 : spectralNorm (similarDiagonal V0 lam0) ≤ 3/2) : ∀ i,‖lam0 i‖ ≤ 2 := by
  intro i
  let : Nonempty (Fin n) := ⟨i⟩
  have hn := spectrum.norm_le_norm_of_mem
    (EigenvectorConstruction.similarDiagonal_eigenvalue_mem_spectrum V0 lam0 i)
  rw [← spectralNorm_eq_l2_opNorm] at hn
  linarith
end SchurFormal.SubdivisionValue
