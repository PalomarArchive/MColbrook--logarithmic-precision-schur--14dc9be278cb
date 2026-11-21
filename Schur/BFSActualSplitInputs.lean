module
public import Schur.BFSActualPrograms
public import Schur.BFSLevelNumericalEntry
public import Schur.LocalSplitContext
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational LocalSplitVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

@[expose] def preparedSplitData (s : MachineState actualLevelProgram)
    (R : ℝ) (horizontal : Bool) (cut : ℝ) : SplitData where
  m:=s.naturals 5
  input:=s.naturals 14
  basis:=s.naturals 15
  work:=s.naturals 16
  count:=s.naturals 18
  width:=s.naturals 19
  terms:=s.naturals 20
  ell:=s.naturals 21
  cap:=s.naturals 17
  horizontal:=horizontal
  cut:=cut
  R:=R

/-- Literal endpoint loading, rounded midpoint and bank transfers establish the
actual SplitInputs contract, including the cached finite sampler constants. -/
theorem cells_to_actual_split_inputs {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState actualLevelProgram) (b : ℕ) (R cut : ℝ) (horizontal : Bool)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 41 (by decide))
    (hs : s.status=.running) (hb : s.precision=some b)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hMagnitude : realValue (s.reals 10)=R^100/4)
    (hLog : realValue (s.reals 11)=samplerReducedLog b (s.naturals 20) 2)
    (hPi : realValue (s.reals 12)=samplerRoundedPi b (s.naturals 20))
    (hCut : realValue ((CellMidpointVM.midpointAfter
      (projectState (midpointEmbedding actualLocalSplitKernel).toRegisterEmbedding 0
        (cellLoadAfter actualLocalSplitKernel s)) b horizontal).reals 5)=cut) :
    let f := runFrom actualLevelProgram A tape s 38
    f.pc=controlLabel actualLocalSplitKernel 1200 (by decide) ∧
      f.usedBits=s.usedBits ∧
      SplitInputs (projectState (numericalEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 f)
        b (preparedSplitData s R horizontal cut) (s.naturals 7) := by
  obtain ⟨hPC,hStatus,hPrecision,hBits,_,hM,hInput,hBasis,hWork,hUsed,hCap,hCount,hWidth,
      hTerms,hEll,hHorizontal,hCutFloat,hMagFloat,hLogFloat,hPiFloat⟩ :=
    cells_to_numerical_entry actualLocalSplitKernel A tape s b horizontal hpc hs hb hh
      hrealTwo hz h1 h2
  refine ⟨hPC,hBits,?_⟩
  constructor
  · exact hStatus
  · exact hPrecision
  · exact hM
  · exact hInput
  · exact hBasis
  · exact hWork
  · exact hUsed
  · exact hCap
  · exact hCount
  · exact hWidth
  · exact hTerms
  · exact hEll
  · exact hHorizontal.trans hh
  · change realValue ((runFrom (levelProgram actualLocalSplitKernel) A tape s 38).reals 160)=cut
    rw [hCutFloat]
    exact hCut
  · change realValue ((runFrom (levelProgram actualLocalSplitKernel) A tape s 38).reals 161)=R^100/4
    rw [hMagFloat]
    exact hMagnitude
  · change realValue ((runFrom (levelProgram actualLocalSplitKernel) A tape s 38).reals 162)=_
    rw [hLogFloat]
    exact hLog
  · change realValue ((runFrom (levelProgram actualLocalSplitKernel) A tape s 38).reals 163)=_
    rw [hPiFloat]
    exact hPi

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
