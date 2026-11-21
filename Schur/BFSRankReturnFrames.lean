module
public import Schur.BFSRankHighFrameParts
public import Schur.BFSLevelRankPartition
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
theorem nontrivial_rank_register_frame {inputOrder cap:ℕ}
    (k:LocalSplitKernel) (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape:Fin cap→Bool) (s:MachineState (levelProgram k)) (horizontal:Bool)
    (hpc:s.pc=controlLabel k 101 (by decide)) (hs:s.status=.running)
    (hh:s.naturals 22=if horizontal then 1 else 0)
    (hrank:0<s.naturals 6) (hfull:s.naturals 6<s.naturals 5)
    (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2) :
    ∀(r:Fin ((levelProgram k).extraNaturals+3)),RankFrameRegister (Fin.val r)→
      (runFrom (levelProgram k) A tape s 118).naturals r=s.naturals r := by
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
  have finalFrame:=nontrivial_cuts_register_frame k A tape middle horizontal hmPC hmStatus hHor hZero hOne hTwo
  have hRun : runFrom (levelProgram k) A tape s 118=
      runFrom (levelProgram k) A tape middle 48 := by
    change runFrom (levelProgram k) A tape s (2+68+48)=_
    rw [runFrom_add,runFrom_add,hBranch]
  rw [hRun]
  intro r hr
  have h24:r≠24:=by
    intro heq;have hv:=congrArg Fin.val heq
    change r.val=24 at hv
    exact hr.2.2.2.2.1 hv
  exact (finalFrame r hr).trans (hmNat r hr.1 h24)

theorem rank_return_register_frames {inputOrder cap:ℕ}
    (k:LocalSplitKernel) (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape:Fin cap→Bool) (s:MachineState (levelProgram k)) (horizontal:Bool)
    (hpc:s.pc=controlLabel k 101 (by decide)) (hs:s.status=.running)
    (hh:s.naturals 22=if horizontal then 1 else 0) (hrank:s.naturals 6≤s.naturals 5)
    (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2) :
    let result:=runFrom (levelProgram k) A tape s (rankReturnSteps (s.naturals 5) (s.naturals 6))
    (∀ (r : Fin ((levelProgram k).extraNaturals + 3)), RankFrameRegister (Fin.val r) → result.naturals r = s.naturals r) ∧
    (∀ (r : Fin (levelProgram k).realRegisters), (r.val < 16 ∨ 18 ≤ r.val) → result.reals r = s.reals r) := by
  dsimp only
  by_cases hZero:s.naturals 6=0
  · simp only [rankReturnSteps,if_pos hZero]
    refine ⟨trivial_rank_register_frame k A tape s horizontal false hpc hs hh hZero hz h1 h2,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,reals⟩:=trivial_rank_return k A tape s horizontal false hpc hs hh hZero hz h1 h2
    intro r _;exact congrFun reals r
  by_cases hFull:s.naturals 6=s.naturals 5
  · simp only [rankReturnSteps,if_neg hZero,if_pos hFull]
    refine ⟨trivial_rank_register_frame k A tape s horizontal true hpc hs hh ⟨hFull,hZero⟩ hz h1 h2,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,reals⟩:=trivial_rank_return k A tape s horizontal true hpc hs hh ⟨hFull,hZero⟩ hz h1 h2
    intro r _;exact congrFun reals r
  · have hpos:0<s.naturals 6:=by omega
    have hlt:s.naturals 6<s.naturals 5:=by omega
    simp only [rankReturnSteps,if_neg hZero,if_neg hFull]
    refine ⟨nontrivial_rank_register_frame k A tape s horizontal hpc hs hh hpos hlt hz h1 h2,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,reals⟩:=nontrivial_rank_return k A tape s horizontal hpc hs hh hpos hlt hz h1 h2
    exact reals

#print axioms nontrivial_rank_register_frame
#print axioms rank_return_register_frames
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
