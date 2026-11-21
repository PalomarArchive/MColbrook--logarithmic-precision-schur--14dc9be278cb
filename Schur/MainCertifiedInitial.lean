module
public import Schur.MainInitialSampleValue
public import Schur.MainFailureEvents
public section
namespace SchurFormal.MainProof
open MainVM ExplicitSchedule ControlGrowth Gaussian RandomWordVM Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

theorem main_initial_witness_of_good {cap n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ)
    (kd kp:ℕ) (tape:FairBitTape cap) (good:¬mainInitialBad A kd kp tape):
    let p:=requestParameters n kd kp
    InitialSampleWitness n (requestedPrecision n kd kp) p.J p.ell p.mU A p.gamma p.zeta p.t p.r
      (segmentTape tape 0 ((n*n)*(p.mU+p.mU))):=Classical.not_not.mp good

theorem main_good_initial_entry {cap n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ)
    (kd kp:ℕ) (hv:Valid n kd kp) (hA:spectralNorm A≤1) (tape:FairBitTape cap)
    (hfit:mainInitialBits n kd kp+2*(requestParameters n kd kp).mG≤cap)
    (good:¬mainInitialBad A kd kp tape):
    let p:=requestParameters n kd kp
    let bits:=segmentTape tape 0 ((n*n)*(p.mU+p.mU))
    let Ghat:=initialSampleMatrix n (requestedPrecision n kd kp) p.J p.ell p.mU bits
    ∃cert:InitialSpectralCertificate n kd kp (requestedPrecision n kd kp) A bits,
      cert.values=mainInitialEigenvalues A kd kp tape ∧
      ∃steps≤mainInitialisationCost n kd kp,
        let out:=runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps
        MainReadyToSubdivide tape A Ghat out kd kp ∧
        QRFactorVM.factorMemoryMatrix n out.memory (BFSHeap.base n .schur)=
          MatrixNewton.similarDiagonal cert.basis cert.values ∧
        (∀r,out.naturals r≤mainNativeEnvelope n kd kp) ∧
        ∀u,u≤steps → ∀r,(runFrom mainProgram A tape
          (SchurFormal.initialState mainProgram n kd kp) u).naturals r≤mainNativeEnvelope n kd kp^(2^48):=by
  let p:=requestParameters n kd kp
  let b:=requestedPrecision n kd kp
  let bits:=segmentTape tape 0 ((n*n)*(p.mU+p.mU))
  let Ghat:=initialSampleMatrix n b p.J p.ell p.mU bits
  have hw:=main_initial_witness_of_good A kd kp tape good
  obtain ⟨cert,hvalues⟩:=initial_eigenvalues_certified n kd kp b hv le_rfl A hA bits hw
  have actual:=initial_witness_sampler_value tape kd kp b hv.1 A hw
  obtain ⟨steps,hsteps,ready,hNat,through⟩:=main_initial_run_some tape A Ghat kd kp hv actual hfit
  refine ⟨cert,hvalues,steps,hsteps,ready,ready.schur.trans cert.formation,hNat,through⟩

end SchurFormal.MainProof
