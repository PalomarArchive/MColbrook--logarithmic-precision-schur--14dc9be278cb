module
public import Schur.BFSLevelTrivialCut
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- Both extreme decoded ranks update one cell and leave the block count unchanged. -/
theorem trivial_rank_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrank : if lower then s.naturals 6=s.naturals 5 ∧ s.naturals 6≠0 else s.naturals 6=0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let f := runFrom (levelProgram k) A tape s (if lower then 22 else 21)
    f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.memory=CellStorage.bisectStoredCell s.memory (s.naturals 13) (s.naturals 3)
        horizontal lower (s.reals 5) ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧ f.naturals 3=s.naturals 4 ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<24 → r≠3 → f.naturals r=s.naturals r) ∧
      CounterFrame k s f ∧ f.reals=s.reals := by
  dsimp only
  let first := trivialCutAfter k s (if lower then 1 else 0)
  let branchTime := if lower then 5 else 4
  have hBranch : runFrom (levelProgram k) A tape s branchTime=first := by
    cases lower with
    | false => exact zero_rank_cut_steps k A tape s hpc hs hz hrank
    | true => exact full_rank_cut_steps k A tape s hpc hs hz hrank.1 hrank.2
  have hh' : first.naturals 22=if horizontal then 1 else 0 := by
    simpa [first,trivialCutAfter,Function.update_apply,Fin.ext_iff] using hh
  have hl' : first.naturals 36=if lower then 1 else 0 := by simp [first,trivialCutAfter,Fin.ext_iff]
  have hphase : first.naturals 25=0 := by simp [first,trivialCutAfter,Fin.ext_iff]
  have hz' : first.naturals 30=0 := by simpa [first,trivialCutAfter,Fin.ext_iff] using hz
  have h1' : first.naturals 31=1 := by simpa [first,trivialCutAfter,Fin.ext_iff] using h1
  have h2' : first.naturals 29=2 := by simpa [first,trivialCutAfter,Fin.ext_iff] using h2
  obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hStart,hNat,hCounter,hReals⟩ :=
    trivial_cut_return k A tape first horizontal lower rfl hs hh' hl' hphase hz' h1' h2'
  have hTime : (if lower then 22 else 21)=branchTime+17 := by cases lower <;> rfl
  rw [hTime,runFrom_add,hBranch]
  refine ⟨hPC,hStatus,?_,hPrecision,hBits,?_,?_,?_,hReals⟩
  · simpa [first,trivialCutAfter,Function.update_apply,Fin.ext_iff] using hMemory
  · simpa [first,trivialCutAfter,Function.update_apply,Fin.ext_iff] using hStart
  · intro r hr h3
    rw [hNat r (Or.inl (by omega)) h3]
    simp [first,trivialCutAfter,Function.update_apply,Fin.ext_iff]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  · exact CounterFrame_trans k s first _ (trivialCut_counter_frame k s _) hCounter

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
