module
public import Schur.RequestedFormation
public section
namespace SchurFormal.ExplicitSchedule
open Gaussian MatrixNewton ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem requested_initial_witness_formation (n kd kp b : ℕ)
    (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) (hA : spectralNorm A ≤ 1)
    (bits : FairBitTape ((n*n)*((requestParameters n kd kp).mU+
      (requestParameters n kd kp).mU)))
    (hActual : ∀ i j, sampleGaussianArray (n*n) b
      (requestParameters n kd kp).J (requestParameters n kd kp).ell
      (requestParameters n kd kp).mU bits (finProdFinEquiv (i,j))=some (Ghat i j))
    (hWitness : InitialSampleWitness n b (requestParameters n kd kp).J
      (requestParameters n kd kp).ell (requestParameters n kd kp).mU A
      (requestParameters n kd kp).gamma (requestParameters n kd kp).zeta
      (requestParameters n kd kp).t (requestParameters n kd kp).r bits) :
    let p := requestParameters n kd kp
    ∃ (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ),
      formationInput b p.gamma A Ghat=similarDiagonal V lam ∧
      spectralNorm (similarDiagonal V lam) ≤ 3/2 ∧
      spectralNorm (A-similarDiagonal V lam) ≤ p.delta/3 ∧
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)*
        spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ p.K0 ∧
      Function.Injective lam ∧
      ∀ i j, i ≠ j → p.g0 ≤ ‖lam i-lam j‖ := by
  obtain ⟨rows,hsample,hentries,hnorm,hregular⟩:=hWitness
  let G : Matrix (Fin n) (Fin n) ℂ:=fun i j=>(rows i).ofLp j
  have hSample : ∀ i j, ‖Ghat i j-G i j‖ ≤ (requestParameters n kd kp).zeta := by
    intro i j
    obtain ⟨z,hz,herror⟩:=hsample (finProdFinEquiv (i,j))
    have heq : z=Ghat i j:=Option.some.inj (hz.symm.trans (hActual i j))
    subst z
    change ‖Ghat i j-(rows (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1).ofLp
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2‖ <= _ at herror
    simpa only [Equiv.symm_apply_apply] using herror
  have hW : ∀ i j, ‖G i j‖ ≤ (requestParameters n kd kp).W := hentries
  have hM :
      matrixFromRows A ((requestParameters n kd kp).gamma/Real.sqrt (n : ℝ)) rows=
        A+(((((requestParameters n kd kp).gamma/Real.sqrt (n : ℝ)) : ℝ) : ℂ)•G) := by
    ext i j
    simp [matrixFromRows,G]
  rw [hM] at hregular
  exact requested_formation_conditioned n kd kp b hv hb A G Ghat hA hW hSample hregular

end SchurFormal.ExplicitSchedule
