module
public import Schur.BFSPreparedRequestPrefix
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

theorem prepared_request_prefix_of_order {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (m : ℕ) (hOrder : s.naturals 5=m) (b : ℕ) (R cut : ℝ) (horizontal : Bool) (r : ℕ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hb2 : 2 ≤ b) (hm : 1 ≤ m)
    (hsmall : (m:ℝ)*roundingUnit b ≤ 1/128) (hdecode : 2*m+1<2^b)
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
    (hC : factorMemoryMatrix m s.memory (s.naturals 14)=C)
    (hScratch : s.naturals 14+2*m*m ≤ s.naturals 26)
    (hsep : s.naturals 14+2*m*m ≤ s.naturals 16)
    (probe : localRankValue b (s.naturals 18) R horizontal cut C=some r)
    (hzero : r≠0) (hfull : r≠m)
    (hFit : s.naturals 7+m*r ≤ s.naturals 17) :
    ∃steps,steps ≤ s.naturals 18*(16384*(m+1)^3)+91*m*m+
        22*m+239 ∧
      let t := runFrom actualLevelProgram A tape s steps
      t.pc=(numericalEmbedding actualLocalSplitKernel).labels 3219 ∧ t.status=.running ∧
      t.precision=some b ∧ t.usedBits=s.usedBits ∧
      t.naturals 192=m ∧ t.naturals 193=s.naturals 14 ∧ t.naturals 196=r ∧
      t.naturals 207=(if horizontal then 1 else 0) ∧ realValue (t.reals 160)=cut ∧
      t.naturals 82=m ∧ t.naturals 83=r ∧
      t.naturals 80=s.naturals 7+m*r ∧ t.naturals 80 ≤ t.naturals 73 ∧
      factorMemoryMatrix m t.memory (s.naturals 14)=C := by
  subst m
  exact prepared_request_prefix A tape s b R cut horizontal r C hb2 hm hsmall hdecode hpc hs hb storage hh hrealTwo hz h1 h2 hMagnitude hLog hPi hCut hC hScratch hsep probe hzero hfull hFit

end SchurFormal.BFSLevelVM
