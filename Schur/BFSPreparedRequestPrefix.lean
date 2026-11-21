module
public import Schur.BFSNumericalRequestPrefix
public import Schur.BFSActualSplitInputs
public import Schur.BFSLevelNumericalEntryFrame
public import Schur.BFSLevelNumericalEntryCut
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

theorem prepared_request_prefix {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b : ℕ) (R cut : ℝ) (horizontal : Bool) (r : ℕ)
    (C : Matrix (Fin (s.naturals 5)) (Fin (s.naturals 5)) ℂ)
    (hb2 : 2 ≤ b) (hm : 1 ≤ s.naturals 5)
    (hsmall : (s.naturals 5:ℝ)*roundingUnit b ≤ 1/128) (hdecode : 2*s.naturals 5+1<2^b)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 41 (by decide))
    (hs : s.status=.running) (hb : s.precision=some b) (storage : StorageInvariant s)
    (hh : s.naturals 22=if horizontal then 1 else 0) (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hMagnitude : realValue (s.reals 10)=R^100/4)
    (hLog : realValue (s.reals 11)=samplerReducedLog b (s.naturals 20) 2)
    (hPi : realValue (s.reals 12)=samplerRoundedPi b (s.naturals 20))
    (hCut : realValue ((CellMidpointVM.midpointAfter
      (projectState (midpointEmbedding actualLocalSplitKernel).toRegisterEmbedding 0
        (cellLoadAfter actualLocalSplitKernel s)) b horizontal).reals 5)=cut)
    (hC : factorMemoryMatrix (s.naturals 5) s.memory (s.naturals 14)=C)
    (hScratch : s.naturals 14+2*s.naturals 5*s.naturals 5 ≤ s.naturals 26)
    (hsep : s.naturals 14+2*s.naturals 5*s.naturals 5 ≤ s.naturals 16)
    (probe : localRankValue b (s.naturals 18) R horizontal cut C=some r)
    (hzero : r≠0) (hfull : r≠s.naturals 5)
    (hFit : s.naturals 7+s.naturals 5*r ≤ s.naturals 17) :
    ∃steps,steps ≤ s.naturals 18*(16384*(s.naturals 5+1)^3)+91*s.naturals 5*s.naturals 5+
        22*s.naturals 5+239 ∧
      let t := runFrom actualLevelProgram A tape s steps
      t.pc=(numericalEmbedding actualLocalSplitKernel).labels 3219 ∧ t.status=.running ∧
      t.precision=some b ∧ t.usedBits=s.usedBits ∧
      t.naturals 192=s.naturals 5 ∧ t.naturals 193=s.naturals 14 ∧ t.naturals 196=r ∧
      t.naturals 207=(if horizontal then 1 else 0) ∧ realValue (t.reals 160)=cut ∧
      t.naturals 82=s.naturals 5 ∧ t.naturals 83=r ∧
      t.naturals 80=s.naturals 7+s.naturals 5*r ∧ t.naturals 80 ≤ t.naturals 73 ∧
      factorMemoryMatrix (s.naturals 5) t.memory (s.naturals 14)=C := by
  let p := preparedSplitData s R horizontal cut
  let f := runFrom actualLevelProgram A tape s 38
  obtain ⟨fpc,fbits,inputs⟩ := cells_to_actual_split_inputs A tape s b R cut horizontal
    hpc hs hb hh hrealTwo hz h1 h2 hMagnitude hLog hPi hCut
  obtain ⟨fmemory,_,_⟩ := cells_to_numerical_frame actualLocalSplitKernel A tape s b horizontal
    hpc hs hb hh hrealTwo hz h1 h2
  change f.usedBits=s.usedBits at fbits
  change f.memory=Function.update s.memory (s.naturals 26) (s.reals 12) at fmemory
  have fC : factorMemoryMatrix p.m f.memory p.input=C := by
    apply (projector_memory_matrix_before s.memory f.memory (s.naturals 14) (s.naturals 26)
      hScratch ?_).trans hC
    intro a ha
    rw [fmemory]
    exact Function.update_of_ne (by omega) _ _
  have fStorage := runFrom_storageInvariant actualLevelProgram A tape s storage 38
  obtain ⟨T,hT,tpc,ts,tp,tb,tm,ti,tr,th,tc,trows,tcols,tend,tfit,tC⟩ :=
    numerical_request_prefix A tape f b p (s.naturals 7) r C hb2 hm hsmall hdecode fpc inputs
      fStorage fC hsep probe hzero hfull hFit
  have execution : runFrom actualLevelProgram A tape s (38+T)=runFrom actualLevelProgram A tape f T :=
    Operational.runFrom_add A tape s 38 T
  refine ⟨38+T,by dsimp [p,preparedSplitData] at hT;omega,?_⟩
  rw [execution]
  exact ⟨tpc,ts,tp,tb.trans fbits,tm,ti,tr,th,tc,trows,tcols,tend,tfit,tC⟩

end SchurFormal.BFSLevelVM
