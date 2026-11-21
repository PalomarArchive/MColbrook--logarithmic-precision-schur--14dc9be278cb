module
public import Schur.BFSPreparedNumericalSome
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM QRFactorVM BFSPhysical
set_option backward.isDefEq.respectTransparency false
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩
theorem prepared_numerical_some_of_order {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b : ℕ) (R cut : ℝ) (horizontal : Bool)
    (m : ℕ) (hOrder : s.naturals 5=m)
    (C : Matrix (Fin (m)) (Fin (m)) ℂ)
    (out : LocalSplitResult (m))
    (hb2 : 2 ≤ b) (hm : 1 ≤ m)
    (hsmall : (m:ℝ)*roundingUnit b ≤ 1/128)
    (hdecode : 2*m+1<2^b) (hell : 1 ≤ s.naturals 21)
    (hem : s.naturals 21 ≤ s.naturals 19) (hwb : s.naturals 19 ≤ b)
    (hJ : 1 ≤ s.naturals 20)
    (hscaled : roundingUnit b*((s.naturals 20:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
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
    (hC : factorMemoryMatrix (m) s.memory (s.naturals 14)=C)
    (hScratch : s.naturals 26<s.naturals 14 ∨
      s.naturals 14+2*m*m ≤ s.naturals 26)
    (hsep : s.naturals 14+2*m*m ≤ s.naturals 16)
    (hBasis : s.naturals 15+2*m*m ≤ s.naturals 16)
    (hused : s.naturals 7 ≤ s.naturals 17)
    (hcap : ∀ r, r ≤ m → s.naturals 7+m*r ≤ s.naturals 17 →
      s.usedBits+2*s.naturals 19*(m*r) ≤ cap)
    (hvalue : localSplitValue tape b (s.naturals 18) (s.naturals 20) (s.naturals 21)
      (s.naturals 19) (s.naturals 17) R horizontal cut C s.usedBits (s.naturals 7)=some out) :
    ∃ steps, steps ≤ (s.naturals 18+2)*32768*(m+1)^3+
        1024*(m+1)^2*(s.naturals 19+s.naturals 20+1)+39 ∧
      let t := runFrom actualLevelProgram A tape s steps
      t.pc=controlLabel actualLocalSplitKernel 74 (by decide) ∧ t.status=.running ∧
      t.precision=some b ∧ t.usedBits=out.nextBit ∧
      t.naturals 196=out.rank.val ∧
      t.naturals 197=(if out.rank.val=0 ∨ out.rank.val=m then 1 else 0) ∧
      t.naturals 198=0 ∧ t.naturals 199=out.nextEntry ∧
      (if out.rank.val=0 ∨ out.rank.val=m then out.basis=1
        else factorMemoryMatrix (m) t.memory (s.naturals 15)=out.basis) ∧
      StorageInvariant t ∧ realValue (t.reals 5)=cut ∧
      (∀ r : Fin (actualLevelProgram.extraNaturals+3), (r.val<32 ∨ 52 ≤ r.val) →
        r.val<64 → t.naturals r=s.naturals r) ∧
      (∀ r : Fin actualLevelProgram.realRegisters, (r.val=4 ∨ 6 ≤ r.val) →
        r.val<32 → t.reals r=s.reals r) ∧
      CounterFrame actualLocalSplitKernel s t ∧
      ∀ a, (a<s.naturals 15 ∨ s.naturals 15+2*m*m ≤ a) →
        (a<s.naturals 16 ∨ LocalSplitWorkspace.envelope (s.naturals 16) (m) ≤ a) →
        a≠s.naturals 26 → t.memory a=s.memory a := by
  subst m
  exact prepared_numerical_some A tape s b R cut horizontal C out hb2 hm hsmall hdecode
    hell hem hwb hJ hscaled hpc hs hb storage hh hrealTwo hz h1 h2 hMagnitude hLog hPi
    hCut hC hScratch hsep hBasis hused hcap hvalue
end SchurFormal.BFSLevelVM
