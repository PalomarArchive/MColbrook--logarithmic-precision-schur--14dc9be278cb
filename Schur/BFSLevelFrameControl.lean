module
public import Schur.BFSSweepControlFrame
public import Schur.BFSLevelFrameCopy
public import Schur.BFSRankReturnFrames
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- Register framing at the same exact time as the concrete frame/partition
refinement. It includes the scratch pointer and both outer level counters. -/
theorem frame_parent_register_frames {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 90 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0) (hrank : s.naturals 6 ≤ s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let T := (20*s.naturals 5+4)*s.naturals 5+19+
      rankReturnSteps (s.naturals 5) (s.naturals 6)
    let f := runFrom (levelProgram k) A tape s T
    (∀ r : Fin ((levelProgram k).extraNaturals+3), FixedSweepNatural r.val →
      f.naturals r=s.naturals r) ∧
    (∀ r : Fin (levelProgram k).realRegisters, FixedSweepReal r.val → f.reals r=s.reals r) ∧
      f.naturals 7=s.naturals 7 := by
  let T₁ := (20*s.naturals 5+4)*s.naturals 5+19
  let g := runFrom (levelProgram k) A tape s T₁
  obtain ⟨gpc,gs,_,_,_,gn,gr,_⟩ := frame_to_cut k A tape s hpc hs hz h1 h2
  have low (j : ℕ) (hj : j<32) (h24 : j≠24) :
      g.naturals ⟨j,by change j<256;omega⟩=s.naturals ⟨j,by change j<256;omega⟩ := by
    apply gn _ (Or.inl hj)
    intro heq;have hv:=congrArg Fin.val heq;change j=24 at hv;omega
  have gM : g.naturals 5=s.naturals 5 := low 5 (by decide) (by decide)
  have gR : g.naturals 6=s.naturals 6 := low 6 (by decide) (by decide)
  have gHor : g.naturals 22=if horizontal then 1 else 0 := (low 22 (by decide) (by decide)).trans hh
  have gZero : g.naturals 30=0 := (low 30 (by decide) (by decide)).trans hz
  have gOne : g.naturals 31=1 := (low 31 (by decide) (by decide)).trans h1
  have gTwo : g.naturals 29=2 := (low 29 (by decide) (by decide)).trans h2
  obtain ⟨rn,rr⟩ := rank_return_register_frames k A tape g horizontal gpc gs gHor
    (by rw [gR,gM];exact hrank) gZero gOne gTwo
  rw [gM,gR] at rn rr
  dsimp only
  rw [Operational.runFrom_add]
  refine ⟨?_,?_,?_⟩
  · intro r h
    have hr : RankFrameRegister r.val := by
      dsimp only [RankFrameRegister,FixedSweepNatural] at *
      omega
    have h24 : r≠24 := by
      intro heq;have hv:=congrArg Fin.val heq;change r.val=24 at hv
      dsimp only [FixedSweepNatural] at h
      omega
    exact (rn r hr).trans (gn r (by dsimp only [FixedSweepNatural] at h;omega) h24)
  · intro r h
    have h16 : r.val<16 := by dsimp only [FixedSweepReal] at h;omega
    exact (rr r (Or.inl h16)).trans (gr r (Or.inl h16))
  · exact (rn 7 (by change RankFrameRegister 7;norm_num [RankFrameRegister])).trans
      (low 7 (by decide) (by decide))

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
