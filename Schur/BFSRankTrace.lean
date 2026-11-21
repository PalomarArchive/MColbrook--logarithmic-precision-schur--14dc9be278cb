module
public import Schur.BFSRankCutTrace
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem trivial_rank_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrank : if lower then s.naturals 6=s.naturals 5 ∧ s.naturals 6≠0
      else s.naturals 6=0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i, i<(if lower then 22 else 21) → (runFrom (levelProgram k) A tape s i).pc≠hook := by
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
  have safeBranch : ∀i, i<branchTime → (runFrom (levelProgram k) A tape s i).pc≠hook := by
    cases lower with
    | false => exact zero_rank_branch_no_hook k hook hookBound A tape s hpc hs hz h1 h2 hrank
    | true => exact full_rank_branch_no_hook k hook hookBound A tape s hpc hs hz h1 h2 hrank.1 hrank.2
  have safeCut:=trivial_cut_no_hook k hook hookBound A tape first horizontal lower
    rfl hs hh' hl' hphase hz' h1' h2'
  have hTime : (if lower then 22 else 21)=branchTime+17 := by cases lower <;>rfl
  rw [hTime]
  apply noHook_append A tape s hook branchTime 17 safeBranch
  rw [hBranch]
  exact safeCut

theorem nontrivial_rank_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrank : 0<s.naturals 6) (hfull : s.naturals 6<s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i, i<118 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
  let entered : MachineState (levelProgram k) := {s with pc:=controlLabel k 110 (by decide)}
  have hBranch := nontrivial_rank_cut_steps k A tape s hpc hs hz (by omega) (by omega)
  let middle := runFrom (levelProgram k) A tape entered 68
  obtain ⟨hmPC,hmStatus,hmMemory,hmPrecision,hmBits,hmNat,hmReal,hmCounter⟩ :=
    cells_to_first_cut k A tape entered rfl hs hz h1 h2
  have hN (r : Fin ((levelProgram k).extraNaturals+3)) (hr : r.val<24) :
      middle.naturals r=s.naturals r :=
    hmNat r (Or.inl (by omega)) (by
      intro heq
      have hv := congrArg Fin.val heq
      change r.val=24 at hv
      omega)
  have hZero : middle.naturals 30=0 := by
    rw [hmNat 30 (Or.inl (by change (30:ℕ)<32; decide)) (by
      intro heq; have hv:=congrArg Fin.val heq; change (30:ℕ)=24 at hv; omega)]
    exact hz
  have hOne : middle.naturals 31=1 := by
    rw [hmNat 31 (Or.inl (by change (31:ℕ)<32; decide)) (by
      intro heq; have hv:=congrArg Fin.val heq; change (31:ℕ)=24 at hv; omega)]
    exact h1
  have hTwo : middle.naturals 29=2 := by
    rw [hmNat 29 (Or.inl (by change (29:ℕ)<32; decide)) (by
      intro heq; have hv:=congrArg Fin.val heq; change (29:ℕ)=24 at hv; omega)]
    exact h2
  have hHor : middle.naturals 22=if horizontal then 1 else 0 :=
    (hN 22 (by change (22:ℕ)<24; decide)).trans hh
  have safeCells:=cells_to_first_cut_no_hook k hook hookBound A tape entered rfl hs hz h1 h2
  have safeCuts:=nontrivial_cuts_no_hook k hook hookBound A tape middle horizontal hmPC hmStatus
    hHor hZero hOne hTwo
  have safeEntered:=noHook_append A tape entered hook 68 48 safeCells safeCuts
  apply noHook_append A tape s hook 2 116
    (nontrivial_rank_branch_no_hook k hook hookBound A tape s hpc hs hz h1 h2
      (by omega) (by omega))
  rw [hBranch]
  exact safeEntered

theorem rank_return_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrank : s.naturals 6≤s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i, i<rankReturnSteps (s.naturals 5) (s.naturals 6) →
      (runFrom (levelProgram k) A tape s i).pc≠hook := by
  by_cases zero : s.naturals 6=0
  · simpa only [rankReturnSteps,if_pos zero,Bool.false_eq_true,ite_false] using
      trivial_rank_no_hook k hook hookBound A tape s horizontal false hpc hs hh zero hz h1 h2
  by_cases full : s.naturals 6=s.naturals 5
  · simpa only [rankReturnSteps,if_neg zero,if_pos full,Bool.true_eq,ite_true] using
      trivial_rank_no_hook k hook hookBound A tape s horizontal true hpc hs hh ⟨full,zero⟩ hz h1 h2
  · simpa only [rankReturnSteps,if_neg zero,if_neg full] using
      nontrivial_rank_no_hook k hook hookBound A tape s horizontal hpc hs hh
        (by omega) (by omega) hz h1 h2

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
