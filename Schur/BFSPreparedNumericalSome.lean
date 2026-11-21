module
public import Schur.BFSActualSplitInputs
public import Schur.BFSActualNumericalCall
public import Schur.BFSLevelNumericalEntryFrame
public import Schur.BFSLevelNumericalEntryCut
public import Schur.BFSScalarSweep
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM QRFactorVM BFSPhysical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

/-- The complete actual prefix from a loaded compact block to its numerical
return. The cut is the actual rounded midpoint, and all random counters are
those of the unchanged finite-tape value algorithm. -/
theorem prepared_numerical_some {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b : ℕ) (R cut : ℝ) (horizontal : Bool)
    (C : Matrix (Fin (s.naturals 5)) (Fin (s.naturals 5)) ℂ)
    (out : LocalSplitResult (s.naturals 5))
    (hb2 : 2 ≤ b) (hm : 1 ≤ s.naturals 5)
    (hsmall : (s.naturals 5:ℝ)*roundingUnit b ≤ 1/128)
    (hdecode : 2*s.naturals 5+1<2^b) (hell : 1 ≤ s.naturals 21)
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
    (hC : factorMemoryMatrix (s.naturals 5) s.memory (s.naturals 14)=C)
    (hScratch : s.naturals 26<s.naturals 14 ∨
      s.naturals 14+2*s.naturals 5*s.naturals 5 ≤ s.naturals 26)
    (hsep : s.naturals 14+2*s.naturals 5*s.naturals 5 ≤ s.naturals 16)
    (hBasis : s.naturals 15+2*s.naturals 5*s.naturals 5 ≤ s.naturals 16)
    (hused : s.naturals 7 ≤ s.naturals 17)
    (hcap : ∀ r, r ≤ s.naturals 5 → s.naturals 7+s.naturals 5*r ≤ s.naturals 17 →
      s.usedBits+2*s.naturals 19*(s.naturals 5*r) ≤ cap)
    (hvalue : localSplitValue tape b (s.naturals 18) (s.naturals 20) (s.naturals 21)
      (s.naturals 19) (s.naturals 17) R horizontal cut C s.usedBits (s.naturals 7)=some out) :
    ∃ steps, steps ≤ (s.naturals 18+2)*32768*(s.naturals 5+1)^3+
        1024*(s.naturals 5+1)^2*(s.naturals 19+s.naturals 20+1)+39 ∧
      let t := runFrom actualLevelProgram A tape s steps
      t.pc=controlLabel actualLocalSplitKernel 74 (by decide) ∧ t.status=.running ∧
      t.precision=some b ∧ t.usedBits=out.nextBit ∧
      t.naturals 196=out.rank.val ∧
      t.naturals 197=(if out.rank.val=0 ∨ out.rank.val=s.naturals 5 then 1 else 0) ∧
      t.naturals 198=0 ∧ t.naturals 199=out.nextEntry ∧
      (if out.rank.val=0 ∨ out.rank.val=s.naturals 5 then out.basis=1
        else factorMemoryMatrix (s.naturals 5) t.memory (s.naturals 15)=out.basis) ∧
      StorageInvariant t ∧ realValue (t.reals 5)=cut ∧
      (∀ r : Fin (actualLevelProgram.extraNaturals+3), (r.val<32 ∨ 52 ≤ r.val) →
        r.val<64 → t.naturals r=s.naturals r) ∧
      (∀ r : Fin actualLevelProgram.realRegisters, (r.val=4 ∨ 6 ≤ r.val) →
        r.val<32 → t.reals r=s.reals r) ∧
      CounterFrame actualLocalSplitKernel s t ∧
      ∀ a, (a<s.naturals 15 ∨ s.naturals 15+2*s.naturals 5*s.naturals 5 ≤ a) →
        (a<s.naturals 16 ∨ LocalSplitWorkspace.envelope (s.naturals 16) (s.naturals 5) ≤ a) →
        a≠s.naturals 26 → t.memory a=s.memory a := by
  let p := preparedSplitData s R horizontal cut
  let f := runFrom actualLevelProgram A tape s 38
  obtain ⟨fpc,fbits,inputs⟩ := cells_to_actual_split_inputs A tape s b R cut horizontal
    hpc hs hb hh hrealTwo hz h1 h2 hMagnitude hLog hPi hCut
  obtain ⟨fmemory,fnat,freal⟩ := cells_to_numerical_frame actualLocalSplitKernel A tape s b
    horizontal hpc hs hb hh hrealTwo hz h1 h2
  change f.usedBits=s.usedBits at fbits
  change f.memory=Function.update s.memory (s.naturals 26) (s.reals 12) at fmemory
  have fstorage := runFrom_storageInvariant actualLevelProgram A tape s storage 38
  have fC : factorMemoryMatrix p.m f.memory p.input=C := by
    change MultiplyVM.memoryMatrix (s.naturals 5) (s.naturals 14) f.memory=C
    change f.memory=Function.update s.memory (s.naturals 26) (s.reals 12) at fmemory
    rw [fmemory]
    exact (memoryMatrix_point_frame s.memory (s.naturals 14) (s.naturals 26) (s.reals 12)
      hScratch).trans hC
  have fcap : ∀ r, r ≤ p.m → s.naturals 7+p.m*r ≤ p.cap →
      f.usedBits+2*p.width*(p.m*r) ≤ cap := by
    intro r hr hfit
    rw [fbits]
    exact hcap r hr hfit
  have fvalue : localSplitValue tape b p.count p.terms p.ell p.width p.cap p.R p.horizontal
      p.cut C f.usedBits (s.naturals 7)=some out := by
    rw [fbits]
    exact hvalue
  obtain ⟨T,hT,tpc,ts,tp,tb,tr,ti,tf,te,tbasis,tstorage,tnat,treal,counters,toutside⟩ :=
    actual_numerical_some A tape f b p (s.naturals 7) C out hb2 hm hsmall hdecode hell hem hwb
      hJ hscaled fpc inputs fstorage fC hsep hBasis hused fcap fvalue
  have execution : runFrom actualLevelProgram A tape s (38+T)=
      runFrom actualLevelProgram A tape f T := Operational.runFrom_add A tape s 38 T
  refine ⟨38+T,by dsimp [p,preparedSplitData] at hT;omega,?_⟩
  rw [execution]
  refine ⟨tpc,ts,tp,tb,tr,ti,tf,te,tbasis,tstorage,?_,?_,?_,?_,?_⟩
  · rw [treal 5 (by change 5<32;decide)]
    have publicCut := cells_to_numerical_public_cut actualLocalSplitKernel A tape s b horizontal
      hpc hs hb hh hrealTwo hz h1 h2
    change f.reals 5=f.reals 160 at publicCut
    rw [publicCut]
    exact inputs.cut
  · intro r hr h64
    exact (tnat r h64).trans (fnat r hr h64)
  · intro r hr h32
    exact (treal r h32).trans (freal r hr h32)
  · apply CounterFrame_trans actualLocalSplitKernel s f _ _ counters
    exact ⟨fnat 58 (Or.inr (by change 52 ≤ 58;decide)) (by change 58<64;decide),
      fnat 59 (Or.inr (by change 52 ≤ 59;decide)) (by change 59<64;decide)⟩
  · intro a ha hw hscratch
    rw [toutside a ha hw,fmemory]
    exact Function.update_of_ne hscratch _ _

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
