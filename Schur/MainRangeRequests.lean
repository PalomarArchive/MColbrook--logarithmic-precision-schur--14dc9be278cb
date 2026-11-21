module
public import Schur.MainProgramLinking
public import Schur.ExecutionRangeRequests
public import Schur.ProjectorUniqueness
public import Schur.LocalRankProbe
public import Schur.QRFactorColumnMemory
public section
namespace SchurFormal.MainProof
open MainVM Operational AdaptiveHistory SubdivisionValue QRFactorVM MatrixNewton
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

@[expose] noncomputable def rangeRequestOfData {m:ℕ} (r:ℕ)
    (C:Matrix (Fin m) (Fin m) ℂ) (horizontal:Bool) (cut:ℝ):RangeRequest where
  dimension:=m
  rank:=r
  projector:=Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ)
    (spectralCutProjector C horizontal cut)

/-- The descriptor is reached after the actual entry-cap test and before the
first bit of the range packet. The selected projector is proof data. -/
@[expose] noncomputable def mainRangeRequest (s:MachineState mainProgram):Option RangeRequest:=
  if s.status=.running ∧ s.pc=mainEmbedding_9.labels 4439 then
    some (rangeRequestOfData (s.naturals (mainN 196))
      (factorMemoryMatrix (s.naturals (mainN 192)) s.memory (s.naturals (mainN 193)))
      (decide (s.naturals (mainN 207)=1)) (realValue (s.reals (mainR 160))))
  else none

theorem main_range_request_at_descriptor (s:MachineState mainProgram)
    (hs:s.status=.running) (hpc:s.pc=mainEmbedding_9.labels 4439):
    mainRangeRequest s=some (rangeRequestOfData (s.naturals (mainN 196))
      (factorMemoryMatrix (s.naturals (mainN 192)) s.memory (s.naturals (mainN 193)))
      (decide (s.naturals (mainN 207)=1)) (realValue (s.reals (mainR 160)))):=by
  simp only [mainRangeRequest,hs,hpc,and_self,ite_true]

theorem main_range_request_elsewhere (s:MachineState mainProgram)
    (h:s.status≠.running ∨ s.pc≠mainEmbedding_9.labels 4439):mainRangeRequest s=none:=by
  simp only [mainRangeRequest]
  split_ifs with hh
  · exact False.elim (h.elim (fun hs=>hs hh.1) (fun hp=>hp hh.2))
  · rfl

theorem main_range_request_charge (s:MachineState mainProgram):
    rangeRequestCharge (mainRangeRequest s)=
      if s.status=.running ∧ s.pc=mainEmbedding_9.labels 4439 then
        s.naturals (mainN 192)*s.naturals (mainN 196) else 0:=by
  simp only [mainRangeRequest]
  split_ifs <;> rfl

theorem main_range_failure_witness {cap m:ℕ} (tape:FairBitTape cap)
    (b ell width:ℕ) (zeta theta:ℝ) (s:MachineState mainProgram)
    (r:ℕ) (C:Matrix (Fin m) (Fin m) ℂ) (horizontal:Bool) (cut:ℝ)
    (hrequest:mainRangeRequest s=some (rangeRequestOfData r C horizontal cut))
    (hadm:Gaussian.RangeHistoryAdmissible
      (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) (spectralCutProjector C horizontal cut)) r)
    (good:¬rangeRequestFailure b ell width zeta theta s.usedBits (mainRangeRequest s) tape):
    Gaussian.RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell width
      (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) (spectralCutProjector C horizontal cut))
      zeta theta (RandomWordVM.segmentTape tape s.usedBits ((m*r)*(width+width))):=by
  rw [hrequest] at good
  change ¬(Gaussian.RangeHistoryAdmissible _ r ∧ ¬_) at good
  exact Classical.byContradiction (fun hn=>good ⟨hadm,hn⟩)

end SchurFormal.MainProof
