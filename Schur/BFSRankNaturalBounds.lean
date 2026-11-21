module
public import Schur.BFSCellCopyNaturalBounds
public import Schur.BFSNontrivialCutsNaturalBounds
public import Schur.BFSTrivialRankNaturalBounds
public import Schur.BFSLevelRankPartition
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem nontrivial_rank_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrank : 0<s.naturals 6) (hfull : s.naturals 6<s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 4≤M) (hNat : ∀r,s.naturals r≤M)
    (hCellFirst : s.naturals 13+4*s.naturals 3+3≤M)
    (hCellChild : s.naturals 13+4*(s.naturals 3+s.naturals 6)+4≤M)
    (hLeader : s.naturals 3+s.naturals 6≤M)
    (hMarkerEnd : s.naturals 11+s.naturals 3+s.naturals 6≤M)
    (hCount : s.naturals 8+1≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s 118).naturals r≤M) ∧
    (∀u,u≤118 → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^128)) := by
  let entered:MachineState (levelProgram k):={s with pc:=controlLabel k 110 (by decide)}
  have branch:=nontrivial_rank_cut_steps k A tape s hpc hs hz (by omega) (by omega)
  let middle:=runFrom (levelProgram k) A tape entered 68
  obtain ⟨pc,status,_,_,_,nat,_,_⟩:=cells_to_first_cut k A tape entered rfl hs hz h1 h2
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
  have copied:=cells_to_first_cut_natural_bounds k A tape entered rfl hs hz h1 h2 M (by omega) hNat hCellChild literal
  have cuts:=nontrivial_cuts_natural_bounds k A tape middle horizontal pc status horizontalEq zero one two M hM copied.1
    (by rw [low 13 (by change 13<24;decide),low 3 (by change 3<24;decide)];exact hCellFirst)
    (by rw [low 13 (by change 13<24;decide),low 3 (by change 3<24;decide),low 6 (by change 6<24;decide)];omega)
    (by rw [low 3 (by change 3<24;decide),low 6 (by change 6<24;decide)];exact hLeader)
    (by rw [low 11 (by change 11<24;decide),low 3 (by change 3<24;decide),low 6 (by change 6<24;decide)];exact hMarkerEnd)
    (by rw [low 8 (by change 8<24;decide)];exact hCount) literal
  constructor
  · have execution:runFrom (levelProgram k) A tape s 118=runFrom (levelProgram k) A tape middle 48:=by
      change runFrom (levelProgram k) A tape s (2+68+48)=_
      rw [runFrom_add,runFrom_add,branch]
    rw [execution];exact cuts.1
  · intro u hu r
    exact runFrom_prefix_naturals_bound A tape s M 128 (by omega) literal hNat u (by omega) r

theorem rank_return_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0) (hrank : s.naturals 6≤s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 4≤M) (hNat : ∀r,s.naturals r≤M)
    (hCellFirst : s.naturals 13+4*s.naturals 3+3≤M)
    (hCellChild : s.naturals 13+4*(s.naturals 3+s.naturals 6)+4≤M)
    (hLeader : s.naturals 3+s.naturals 6≤M)
    (hMarkerEnd : s.naturals 11+s.naturals 3+s.naturals 6≤M)
    (hCount : s.naturals 8+1≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s (rankReturnSteps (s.naturals 5) (s.naturals 6))).naturals r≤M) ∧
    (∀u,u≤rankReturnSteps (s.naturals 5) (s.naturals 6) → ∀r,
      (runFrom (levelProgram k) A tape s u).naturals r≤M^(2^128)) := by
  constructor
  · by_cases zero:s.naturals 6=0
    · simpa only [rankReturnSteps,if_pos zero,Bool.false_eq_true,ite_false] using
        (trivial_rank_natural_bounds k A tape s horizontal false hpc hs hh zero hz h1 h2 M hM hNat hCellFirst literal).1
    by_cases full:s.naturals 6=s.naturals 5
    · simpa only [rankReturnSteps,if_neg zero,if_pos full,Bool.true_eq,ite_true] using
        (trivial_rank_natural_bounds k A tape s horizontal true hpc hs hh ⟨full,zero⟩ hz h1 h2 M hM hNat hCellFirst literal).1
    · simpa only [rankReturnSteps,if_neg zero,if_neg full] using
        (nontrivial_rank_natural_bounds k A tape s horizontal hpc hs hh (by omega) (by omega)
          hz h1 h2 M hM hNat hCellFirst hCellChild hLeader hMarkerEnd hCount literal).1
  · intro u hu r
    apply runFrom_prefix_naturals_bound A tape s M 128 (by omega) literal hNat u _ r
    have time:rankReturnSteps (s.naturals 5) (s.naturals 6)≤128:=by unfold rankReturnSteps;split_ifs <;>decide
    omega

#print axioms nontrivial_rank_natural_bounds
#print axioms rank_return_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
