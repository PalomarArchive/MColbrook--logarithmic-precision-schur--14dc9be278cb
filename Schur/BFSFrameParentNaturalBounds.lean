module
public import Schur.BFSFrameCopyNaturalBounds
public import Schur.BFSRankNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem frame_parent_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 90 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0) (hrank : s.naturals 6≤s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 4≤M) (hNat : ∀r,s.naturals r≤M)
    (hOrder : s.naturals 3+s.naturals 5≤s.naturals 0)
    (hFrameEnd : s.naturals 10+2*s.naturals 0*(s.naturals 3+s.naturals 5)≤M)
    (hCellFirst : s.naturals 13+4*s.naturals 3+3≤M)
    (hCellChild : s.naturals 13+4*(s.naturals 3+s.naturals 6)+4≤M)
    (hLeader : s.naturals 3+s.naturals 6≤M)
    (hMarkerEnd : s.naturals 11+s.naturals 3+s.naturals 6≤M)
    (hCount : s.naturals 8+1≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    let T:=(20*s.naturals 5+4)*s.naturals 5+19+rankReturnSteps (s.naturals 5) (s.naturals 6)
    (∀r,(runFrom (levelProgram k) A tape s T).naturals r≤M) ∧
    (∀u,u≤T → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^128)) := by
  dsimp only
  let T1:=(20*s.naturals 5+4)*s.naturals 5+19
  let middle:=runFrom (levelProgram k) A tape s T1
  obtain ⟨pc,status,_,_,_,nat,_,_⟩:=frame_to_cut k A tape s hpc hs hz h1 h2
  have frame (r : Fin ((levelProgram k).extraNaturals+3)) (hr:r.val<32) (h24:r≠24) :
      middle.naturals r=s.naturals r:=nat r (Or.inl hr) h24
  have low (r : Fin ((levelProgram k).extraNaturals+3)) (hr:r.val<24) :
      middle.naturals r=s.naturals r:=frame r (by omega)
        (by intro heq;have hv:=congrArg Fin.val heq;change r.val=24 at hv;omega)
  have zero:middle.naturals 30=0:=(frame 30 (by change 30<32;decide)
    (by intro heq;have hv:=congrArg Fin.val heq;change (30:ℕ)=24 at hv;omega)).trans hz
  have one:middle.naturals 31=1:=(frame 31 (by change 31<32;decide)
    (by intro heq;have hv:=congrArg Fin.val heq;change (31:ℕ)=24 at hv;omega)).trans h1
  have two:middle.naturals 29=2:=(frame 29 (by change 29<32;decide)
    (by intro heq;have hv:=congrArg Fin.val heq;change (29:ℕ)=24 at hv;omega)).trans h2
  have horizontalEq:middle.naturals 22=if horizontal then 1 else 0:=(low 22 (by change 22<24;decide)).trans hh
  have copied:=frame_to_cut_natural_bounds k A tape s M hpc hs hz h1 h2 (by omega) hNat hOrder hFrameEnd literal
  have ranks:=rank_return_natural_bounds k A tape middle horizontal pc status horizontalEq
    (by rw [low 6 (by change 6<24;decide),low 5 (by change 5<24;decide)];exact hrank)
    zero one two M hM copied.1
    (by rw [low 13 (by change 13<24;decide),low 3 (by change 3<24;decide)];exact hCellFirst)
    (by rw [low 13 (by change 13<24;decide),low 3 (by change 3<24;decide),low 6 (by change 6<24;decide)];exact hCellChild)
    (by rw [low 3 (by change 3<24;decide),low 6 (by change 6<24;decide)];exact hLeader)
    (by rw [low 11 (by change 11<24;decide),low 3 (by change 3<24;decide),low 6 (by change 6<24;decide)];exact hMarkerEnd)
    (by rw [low 8 (by change 8<24;decide)];exact hCount) literal
  rw [low 5 (by change 5<24;decide),low 6 (by change 6<24;decide)] at ranks
  constructor
  · rw [runFrom_add];exact ranks.1
  · exact prefix_naturals_append A tape s middle T1 _ (M^(2^128)) rfl
      (fun u hu r=>(copied.2 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide))) ranks.2

#print axioms frame_parent_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
