module
public import Schur.RequestedInitialFormation
public import Schur.RequestedFailureLedger
public import Schur.SamplerPacketIndex
public section
namespace SchurFormal.MainProof
open ExplicitSchedule ControlGrowth Gaussian SubdivisionValue MatrixNewton RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

@[expose] noncomputable def initialSampleMatrix (n b J ell width:ℕ)
    (bits:FairBitTape ((n*n)*(width+width))):Matrix (Fin n) (Fin n) ℂ:=
  fun i j=>(sampleGaussianArray (n*n) b J ell width bits (finProdFinEquiv (i,j))).getD 0

theorem initial_witness_actual_entries (n b J ell width:ℕ)
    (bits:FairBitTape ((n*n)*(width+width))) (A:Matrix (Fin n) (Fin n) ℂ)
    (gamma zeta t r:ℝ) (hw:InitialSampleWitness n b J ell width A gamma zeta t r bits):
    ∀i j,sampleGaussianArray (n*n) b J ell width bits (finProdFinEquiv (i,j))=
      some (initialSampleMatrix n b J ell width bits i j):=by
  obtain ⟨rows,sample,_⟩:=hw
  intro i j
  obtain ⟨z,hz,_⟩:=sample (finProdFinEquiv (i,j))
  simp only [initialSampleMatrix,hz,Option.getD_some]

theorem requested_initial_witness_materialises {cap n:ℕ}
    (tape:FairBitTape cap) (kd kp b:ℕ) (hv:Valid n kd kp) (hb:requestedPrecision n kd kp≤b)
    (A:Matrix (Fin n) (Fin n) ℂ) (hA:spectralNorm A≤1)
    (hw:InitialSampleWitness n b (requestParameters n kd kp).J (requestParameters n kd kp).ell
      (requestParameters n kd kp).mU A (requestParameters n kd kp).gamma (requestParameters n kd kp).zeta
      (requestParameters n kd kp).t (requestParameters n kd kp).r
      (segmentTape tape 0 ((n*n)*((requestParameters n kd kp).mU+(requestParameters n kd kp).mU)))):
    let p:=requestParameters n kd kp
    ∃(Ghat:Matrix (Fin n) (Fin n) ℂ) (V:(Matrix (Fin n) (Fin n) ℂ)ˣ) (lam:Fin n→ℂ),
      samplerMatrixAt tape 0 0 (n^3) b p.J p.ell p.mU n n=some (Ghat,2*p.mU*(n*n),n*n) ∧
      formationInput b p.gamma A Ghat=similarDiagonal V lam ∧
      spectralNorm (similarDiagonal V lam)≤3/2 ∧ spectralNorm (A-similarDiagonal V lam)≤p.delta/3 ∧
      spectralNorm (V:Matrix (Fin n) (Fin n) ℂ)*spectralNorm ((V:Matrix (Fin n) (Fin n) ℂ)⁻¹)≤p.K0 ∧
      Function.Injective lam ∧ ∀i j,i≠j → p.g0≤‖lam i-lam j‖:=by
  let p:=requestParameters n kd kp
  let bits:=segmentTape tape 0 ((n*n)*(p.mU+p.mU))
  let Ghat:=initialSampleMatrix n b p.J p.ell p.mU bits
  have actual:∀i j,sampleGaussianArray (n*n) b p.J p.ell p.mU bits (finProdFinEquiv (i,j))=some (Ghat i j):=
    initial_witness_actual_entries n b p.J p.ell p.mU bits A p.gamma p.zeta p.t p.r hw
  obtain ⟨V,lam,hValue,hNorm,hError,hCondition,hInjective,hGap⟩:=
    requested_initial_witness_formation n kd kp b hv hb A Ghat hA bits actual hw
  refine ⟨Ghat,V,lam,?_,hValue,hNorm,hError,hCondition,hInjective,hGap⟩
  apply (samplerMatrixAt_some_iff tape 0 0 (n^3) b p.J p.ell p.mU n n Ghat (2*p.mU*(n*n)) (n*n)).mpr
  refine ⟨?_,by omega,by omega,?_⟩
  · have hh:n^2≤n^3:=Nat.pow_le_pow_right hv.1 (by decide:2≤3)
    simpa only [Nat.zero_add,pow_two] using hh
  · intro i j
    rw [samplerMatrixEntries_eq_array]
    exact actual i j

end SchurFormal.MainProof
