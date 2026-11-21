module
public import Schur.BFSActualSplitInputs
public import Schur.BFSActualNumericalAllPaths
public import Schur.BFSLevelNumericalEntryFrame
public import Schur.BFSLevelNumericalEntryCut
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

@[expose] noncomputable def preparedActualCut (s : MachineState actualLevelProgram)
    (b : ℕ) (horizontal : Bool) : ℝ :=
  realValue ((CellMidpointVM.midpointAfter
    (projectState (midpointEmbedding actualLocalSplitKernel).toRegisterEmbedding 0
      (cellLoadAfter actualLocalSplitKernel s)) b horizontal).reals 5)

/-- Argument preparation followed by the actual finite numerical child returns
on every tape. Its cut is the computed midpoint, without a spectral hypothesis. -/
theorem prepared_numerical_all_paths {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b : ℕ) (R : ℝ) (horizontal : Bool)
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
    (hsep : s.naturals 14+2*s.naturals 5*s.naturals 5 ≤ s.naturals 16)
    (hBasis : s.naturals 15+2*s.naturals 5*s.naturals 5 ≤ s.naturals 16)
    (hused : s.naturals 7 ≤ s.naturals 17)
    (hcap : ∀ r, r ≤ s.naturals 5 → s.naturals 7+s.naturals 5*r ≤ s.naturals 17 →
      s.usedBits+2*s.naturals 19*(s.naturals 5*r) ≤ cap) :
    ∃ steps, steps ≤ (s.naturals 18+2)*32768*(s.naturals 5+1)^3+
        1024*(s.naturals 5+1)^2*(s.naturals 19+s.naturals 20+1)+39 ∧
      let t := runFrom actualLevelProgram A tape s steps
      t.pc=controlLabel actualLocalSplitKernel 74 (by decide) ∧ t.status=.running ∧
      t.precision=some b ∧ t.usedBits ≤ s.usedBits+2*s.naturals 19*(s.naturals 5*s.naturals 5) ∧
      (t.naturals 198=0 ∨ t.naturals 198=1) ∧
      (t.naturals 197=0 ∨ t.naturals 197=1) ∧
      (t.naturals 198=0 → t.naturals 196 ≤ s.naturals 5) ∧
      (s.naturals 7 ≤ t.naturals 199 ∧ t.naturals 199 ≤ s.naturals 17) ∧
      StorageInvariant t ∧ realValue (t.reals 5)=preparedActualCut s b horizontal ∧
      (∀ r : Fin (actualLevelProgram.extraNaturals+3), (r.val<32 ∨ 52 ≤ r.val) →
        r.val<64 → t.naturals r=s.naturals r) ∧
      (∀ r : Fin actualLevelProgram.realRegisters, (r.val=4 ∨ 6 ≤ r.val) →
        r.val<32 → t.reals r=s.reals r) ∧
      CounterFrame actualLocalSplitKernel s t ∧
      ∀ a, (a<s.naturals 15 ∨ s.naturals 15+2*s.naturals 5*s.naturals 5 ≤ a) →
        (a<s.naturals 16 ∨ LocalSplitWorkspace.envelope (s.naturals 16) (s.naturals 5) ≤ a) →
        a≠s.naturals 26 → t.memory a=s.memory a := by
  let cut := preparedActualCut s b horizontal
  let p := preparedSplitData s R horizontal cut
  let f := runFrom actualLevelProgram A tape s 38
  obtain ⟨fpc,fbits,inputs⟩ := cells_to_actual_split_inputs A tape s b R cut horizontal
    hpc hs hb hh hrealTwo hz h1 h2 hMagnitude hLog hPi rfl
  obtain ⟨fmemory,fnat,freal⟩ := cells_to_numerical_frame actualLocalSplitKernel A tape s b
    horizontal hpc hs hb hh hrealTwo hz h1 h2
  change f.usedBits=s.usedBits at fbits
  change f.memory=Function.update s.memory (s.naturals 26) (s.reals 12) at fmemory
  have fstorage := runFrom_storageInvariant actualLevelProgram A tape s storage 38
  have fcap : ∀ r, r ≤ p.m → s.naturals 7+p.m*r ≤ p.cap →
      f.usedBits+2*p.width*(p.m*r) ≤ cap := by
    intro r hr hfit
    rw [fbits]
    exact hcap r hr hfit
  obtain ⟨T,hT,tpc,ts,tp,tb,tf,ti,tr,te,tstorage,tnat,treal,counters,toutside⟩ :=
    actual_numerical_all_paths A tape f b p (s.naturals 7) hb2 hm hsmall hdecode hell hem hwb
      hJ hscaled fpc inputs fstorage hsep hBasis hused fcap
  have execution : runFrom actualLevelProgram A tape s (38+T)=
      runFrom actualLevelProgram A tape f T := Operational.runFrom_add A tape s 38 T
  refine ⟨38+T,by dsimp [p,preparedSplitData] at hT;omega,?_⟩
  rw [execution]
  refine ⟨tpc,ts,tp,?_,tf,ti,tr,te,tstorage,?_,?_,?_,?_,?_⟩
  · rw [fbits] at tb
    exact tb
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

#print axioms prepared_numerical_all_paths
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
