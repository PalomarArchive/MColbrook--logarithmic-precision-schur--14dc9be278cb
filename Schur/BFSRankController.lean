module
public import Schur.BFSRankReturnFrames
public import Schur.BFSSweepControlFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem rank_return_fields {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0) (hrank : s.naturals 6≤s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let t:=runFrom (levelProgram k) A tape s (rankReturnSteps (s.naturals 5) (s.naturals 6))
    t.pc=controlLabel k 12 (by decide) ∧ t.status=.running ∧
      t.precision=s.precision ∧ t.usedBits=s.usedBits ∧ t.naturals 3=s.naturals 4 ∧
      t.naturals 8=s.naturals 8+(if 0<s.naturals 6 ∧ s.naturals 6<s.naturals 5 then 1 else 0) ∧
      t.naturals 7=s.naturals 7 ∧ t.naturals 23=s.naturals 23 := by
  dsimp only
  by_cases hzero:s.naturals 6=0
  · simp only [rankReturnSteps,if_pos hzero]
    obtain ⟨pc,status,_,precision,bits,start,nat,_,_⟩:=
      trivial_rank_return k A tape s horizontal false hpc hs hh hzero hz h1 h2
    refine ⟨pc,status,precision,bits,start,?_,?_,?_⟩
    · simpa only [Bool.false_eq_true,ite_false,hzero,lt_self_iff_false,false_and,Nat.add_zero] using
        nat 8 (by change 8<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (8:ℕ)=3 at hv;omega)
    · exact nat 7 (by change 7<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (7:ℕ)=3 at hv;omega)
    · exact nat 23 (by change 23<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (23:ℕ)=3 at hv;omega)
  by_cases hfull:s.naturals 6=s.naturals 5
  · simp only [rankReturnSteps,if_neg hzero,if_pos hfull]
    obtain ⟨pc,status,_,precision,bits,start,nat,_,_⟩:=
      trivial_rank_return k A tape s horizontal true hpc hs hh ⟨hfull,hzero⟩ hz h1 h2
    refine ⟨pc,status,precision,bits,start,?_,?_,?_⟩
    · simpa only [Bool.true_eq,ite_true,hfull,lt_self_iff_false,and_false,ite_false,Nat.add_zero] using
        nat 8 (by change 8<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (8:ℕ)=3 at hv;omega)
    · exact nat 7 (by change 7<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (7:ℕ)=3 at hv;omega)
    · exact nat 23 (by change 23<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (23:ℕ)=3 at hv;omega)
  · have hp:0<s.naturals 6:=by omega
    have hl:s.naturals 6<s.naturals 5:=by omega
    simp only [rankReturnSteps,if_neg hzero,if_neg hfull]
    obtain ⟨pc,status,_,precision,bits,start,count,nat,_,_⟩:=
      nontrivial_rank_return k A tape s horizontal hpc hs hh hp hl hz h1 h2
    refine ⟨pc,status,precision,bits,start,?_,?_,?_⟩
    · simpa only [if_pos (show 0<s.naturals 6 ∧ s.naturals 6<s.naturals 5 from ⟨hp,hl⟩)] using count
    · exact nat 7 (by change 7<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (7:ℕ)=3 at hv;omega) (by intro heq;have hv:=congrArg Fin.val heq;change (7:ℕ)=8 at hv;omega)
    · exact nat 23 (by change 23<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (23:ℕ)=3 at hv;omega) (by intro heq;have hv:=congrArg Fin.val heq;change (23:ℕ)=8 at hv;omega)

theorem rank_return_sweep_frame {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0) (hrank : s.naturals 6≤s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    SweepControlFrame k s (runFrom (levelProgram k) A tape s
      (rankReturnSteps (s.naturals 5) (s.naturals 6))) := by
  have fields:=rank_return_fields k A tape s horizontal hpc hs hh hrank hz h1 h2
  have frames:=rank_return_register_frames k A tape s horizontal hpc hs hh hrank hz h1 h2
  refine ⟨fields.2.1,fields.2.2.1,?_,?_⟩
  · intro r hr
    apply frames.1 r
    dsimp only [FixedSweepNatural] at hr
    dsimp only [RankFrameRegister]
    omega
  · intro r hr
    apply frames.2 r
    dsimp only [FixedSweepReal] at hr
    omega

#print axioms rank_return_fields
#print axioms rank_return_sweep_frame
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM

