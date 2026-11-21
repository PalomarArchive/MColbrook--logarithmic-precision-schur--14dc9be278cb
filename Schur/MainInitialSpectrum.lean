module
public import Schur.MainInitialWitness
public section
namespace SchurFormal.MainProof
open ExplicitSchedule ControlGrowth Gaussian SubdivisionValue MatrixNewton RandomWordVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- Proof data selected from the initial finite packet. No later random bits
occur in this definition. -/
structure InitialSpectralCertificate (n kd kp b:ℕ)
    (A:Matrix (Fin n) (Fin n) ℂ)
    (bits:FairBitTape ((n*n)*((requestParameters n kd kp).mU+
      (requestParameters n kd kp).mU))) where
  basis : (Matrix (Fin n) (Fin n) ℂ)ˣ
  values : Fin n→ℂ
  formation : formationInput b (requestParameters n kd kp).gamma A
      (initialSampleMatrix n b (requestParameters n kd kp).J
        (requestParameters n kd kp).ell (requestParameters n kd kp).mU bits)=
      similarDiagonal basis values
  norm : spectralNorm (similarDiagonal basis values)≤3/2
  error : spectralNorm (A-similarDiagonal basis values)≤(requestParameters n kd kp).delta/3
  condition : spectralNorm (basis:Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((basis:Matrix (Fin n) (Fin n) ℂ)⁻¹)≤(requestParameters n kd kp).K0
  injective : Function.Injective values
  gap : ∀i j,i≠j → (requestParameters n kd kp).g0≤‖values i-values j‖

@[expose] noncomputable def initialEigenvalues (n kd kp b:ℕ)
    (A:Matrix (Fin n) (Fin n) ℂ)
    (bits:FairBitTape ((n*n)*((requestParameters n kd kp).mU+
      (requestParameters n kd kp).mU))):Fin n→ℂ:=
  if h:Nonempty (InitialSpectralCertificate n kd kp b A bits) then
    (Classical.choice h).values else fun _=>0

theorem initial_witness_spectral_certificate (n kd kp b:ℕ) (hv:Valid n kd kp)
    (hb:requestedPrecision n kd kp≤b) (A:Matrix (Fin n) (Fin n) ℂ)
    (hA:spectralNorm A≤1)
    (bits:FairBitTape ((n*n)*((requestParameters n kd kp).mU+
      (requestParameters n kd kp).mU)))
    (hw:InitialSampleWitness n b (requestParameters n kd kp).J (requestParameters n kd kp).ell
      (requestParameters n kd kp).mU A (requestParameters n kd kp).gamma
      (requestParameters n kd kp).zeta (requestParameters n kd kp).t
      (requestParameters n kd kp).r bits):
    Nonempty (InitialSpectralCertificate n kd kp b A bits):=by
  let p:=requestParameters n kd kp
  let Ghat:=initialSampleMatrix n b p.J p.ell p.mU bits
  obtain ⟨V,lam,hValue,hNorm,hError,hCondition,hInjective,hGap⟩:=
    requested_initial_witness_formation n kd kp b hv hb A Ghat hA bits
      (initial_witness_actual_entries n b p.J p.ell p.mU bits A p.gamma p.zeta p.t p.r hw) hw
  exact ⟨⟨V,lam,hValue,hNorm,hError,hCondition,hInjective,hGap⟩⟩

theorem initial_eigenvalues_certified (n kd kp b:ℕ) (hv:Valid n kd kp)
    (hb:requestedPrecision n kd kp≤b) (A:Matrix (Fin n) (Fin n) ℂ)
    (hA:spectralNorm A≤1)
    (bits:FairBitTape ((n*n)*((requestParameters n kd kp).mU+
      (requestParameters n kd kp).mU)))
    (hw:InitialSampleWitness n b (requestParameters n kd kp).J (requestParameters n kd kp).ell
      (requestParameters n kd kp).mU A (requestParameters n kd kp).gamma
      (requestParameters n kd kp).zeta (requestParameters n kd kp).t
      (requestParameters n kd kp).r bits):
    ∃cert:InitialSpectralCertificate n kd kp b A bits,
      cert.values=initialEigenvalues n kd kp b A bits:=by
  have hc:=initial_witness_spectral_certificate n kd kp b hv hb A hA bits hw
  exact ⟨Classical.choice hc,by simp only [initialEigenvalues,dif_pos hc]⟩

end SchurFormal.MainProof
