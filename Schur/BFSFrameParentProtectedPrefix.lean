module
public import Schur.BFSLevelRankMemory
public import Schur.BFSLevelFrameCopy
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem frame_parent_protected_prefix {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 90 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0) (hrank : s.naturals 6≤s.naturals 5)
    (hm : 0<s.naturals 5) (hbound : s.naturals 3+s.naturals 5≤s.naturals 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (a : ℕ) (haFrame : a<s.naturals 10) (haCells : a<s.naturals 13)
    (haMarker : a<s.naturals 11) :
    (runFrom (levelProgram k) A tape s ((20*s.naturals 5+4)*s.naturals 5+19+
      rankReturnSteps (s.naturals 5) (s.naturals 6))).memory a=s.memory a := by
  let T:=(20*s.naturals 5+4)*s.naturals 5+19
  let middle:=runFrom (levelProgram k) A tape s T
  obtain ⟨pc,status,memory,_,_,nat,_,_⟩:=frame_to_cut k A tape s hpc hs hz h1 h2
  have low (r : Fin ((levelProgram k).extraNaturals+3)) (hr:r.val<32) (h24:r≠24) :
      middle.naturals r=s.naturals r:=nat r (Or.inl hr) h24
  have small (r : Fin ((levelProgram k).extraNaturals+3)) (hr:r.val<24) :
      middle.naturals r=s.naturals r:=low r (by omega)
        (by intro heq;have hv:=congrArg Fin.val heq;change r.val=24 at hv;omega)
  have zero:middle.naturals 30=0:=(low 30 (by change 30<32;decide)
    (by intro heq;have hv:=congrArg Fin.val heq;change (30:ℕ)=24 at hv;omega)).trans hz
  have one:middle.naturals 31=1:=(low 31 (by change 31<32;decide)
    (by intro heq;have hv:=congrArg Fin.val heq;change (31:ℕ)=24 at hv;omega)).trans h1
  have two:middle.naturals 29=2:=(low 29 (by change 29<32;decide)
    (by intro heq;have hv:=congrArg Fin.val heq;change (29:ℕ)=24 at hv;omega)).trans h2
  let rank:Fin (s.naturals 5+1):=⟨s.naturals 6,by omega⟩
  have suffix:=rank_return_memory_outside k A tape middle horizontal (s.naturals 0)
    (s.naturals 5) (s.naturals 3) (s.naturals 13) (s.naturals 11) rank hm hbound
    pc status ((small 22 (by change 22<24;decide)).trans hh)
    (small 3 (by change 3<24;decide)) (small 5 (by change 5<24;decide))
    (small 6 (by change 6<24;decide)) (small 13 (by change 13<24;decide))
    (small 11 (by change 11<24;decide)) zero one two a (Or.inl haCells) (Or.inl haMarker)
  rw [runFrom_add]
  apply suffix.trans
  rw [memory]
  apply copyAfter_memory_outside_all
  intro i hi j hj e heq
  dsimp only [targetAddress,FrameStorage.frameCopyConfig,MultiplyVM.address] at heq
  omega

#print axioms frame_parent_protected_prefix
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
