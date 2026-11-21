module
public import Schur.MainInitialWitness
public section
namespace SchurFormal.MainProof
open ExplicitSchedule ControlGrowth Gaussian SubdivisionValue MatrixNewton RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem initial_witness_sampler_value {cap n:ℕ} (tape:FairBitTape cap)
    (kd kp b:ℕ) (hn:0<n) (A:Matrix (Fin n) (Fin n) ℂ)
    (hw:InitialSampleWitness n b (requestParameters n kd kp).J (requestParameters n kd kp).ell
      (requestParameters n kd kp).mU A (requestParameters n kd kp).gamma
      (requestParameters n kd kp).zeta (requestParameters n kd kp).t (requestParameters n kd kp).r
      (segmentTape tape 0 ((n*n)*((requestParameters n kd kp).mU+(requestParameters n kd kp).mU)))):
    let p:=requestParameters n kd kp
    let bits:=segmentTape tape 0 ((n*n)*(p.mU+p.mU))
    samplerMatrixAt tape 0 0 (n^3) b p.J p.ell p.mU n n=
      some (initialSampleMatrix n b p.J p.ell p.mU bits,2*p.mU*(n*n),n*n):=by
  let p:=requestParameters n kd kp
  let bits:=segmentTape tape 0 ((n*n)*(p.mU+p.mU))
  let Ghat:=initialSampleMatrix n b p.J p.ell p.mU bits
  apply (samplerMatrixAt_some_iff tape 0 0 (n^3) b p.J p.ell p.mU n n Ghat (2*p.mU*(n*n)) (n*n)).mpr
  refine ⟨?_,by omega,by omega,?_⟩
  · have hh:n^2≤n^3:=Nat.pow_le_pow_right hn (by decide:2≤3)
    simpa only [Nat.zero_add,pow_two] using hh
  · intro i j
    rw [samplerMatrixEntries_eq_array]
    exact initial_witness_actual_entries n b p.J p.ell p.mU bits A p.gamma p.zeta p.t p.r hw i j

end SchurFormal.MainProof
