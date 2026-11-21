module
public import Schur.BFSLevelTrivialCut
public import Schur.BFSCellPhaseNaturalBounds
public import Schur.BFSControlNaturalReset
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem trivial_cut_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 140 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hl : s.naturals 36=if lower then 1 else 0) (hphase : s.naturals 25=0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 4≤M) (hNat : ∀r,s.naturals r≤M)
    (hCell : s.naturals 13+4*s.naturals 38+3≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s 17).naturals r≤M) ∧
    (∀u,u≤17 → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64)) := by
  let middle:=runFrom (levelProgram k) A tape s 14
  obtain ⟨pc,status,_,_,_,nat,_,_⟩:=endpoint_phase_steps k A tape s horizontal lower hpc hs hh hl hz h1 h2
  have zero:middle.naturals 30=0:=(nat 30 (Or.inl (by change 30<32;decide))).trans hz
  have one:middle.naturals 31=1:=(nat 31 (Or.inl (by change 31<32;decide))).trans h1
  have two:middle.naturals 29=2:=(nat 29 (Or.inl (by change 29<32;decide))).trans h2
  have phase:middle.naturals 25=0:=(nat 25 (Or.inl (by change 25<32;decide))).trans hphase
  let resumed:MachineState (levelProgram k):={middle with pc:=controlLabel k 26 (by decide)}
  have dispatch:=cut_trivial_dispatch k A tape middle pc status zero phase
  have advance:=advance_steps k A tape resumed rfl status zero one two
  have execution:runFrom (levelProgram k) A tape s 17=advanceAfter k resumed:=by
    change runFrom (levelProgram k) A tape s (14+1+2)=_
    rw [runFrom_add,runFrom_add,dispatch,advance]
  have endpoint:=endpoint_phase_natural_bounds k A tape s horizontal lower hpc hs hh hl hz h1 h2 M hM hNat hCell literal
  constructor
  · rw [execution];exact advance_natural_reset k resumed M endpoint.1
  · exact sweep_fixed_prefix_naturals k A tape s M 17 (by omega) literal hNat (by decide)

theorem trivial_rank_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrank : if lower then s.naturals 6=s.naturals 5 ∧ s.naturals 6≠0 else s.naturals 6=0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 4≤M) (hNat : ∀r,s.naturals r≤M)
    (hCell : s.naturals 13+4*s.naturals 3+3≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s (if lower then 22 else 21)).naturals r≤M) ∧
    (∀u,u≤(if lower then 22 else 21) → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64)) := by
  let first:=trivialCutAfter k s (if lower then 1 else 0)
  let branchTime:=if lower then 5 else 4
  have branch:runFrom (levelProgram k) A tape s branchTime=first:=by
    cases lower with
    | false=>exact zero_rank_cut_steps k A tape s hpc hs hz hrank
    | true=>exact full_rank_cut_steps k A tape s hpc hs hz hrank.1 hrank.2
  have firstHor:first.naturals 22=if horizontal then 1 else 0:=by
    simpa [first,trivialCutAfter,Function.update_apply,Fin.ext_iff] using hh
  have firstLower:first.naturals 36=if lower then 1 else 0:=by simp [first,trivialCutAfter,Fin.ext_iff]
  have firstPhase:first.naturals 25=0:=by simp [first,trivialCutAfter,Fin.ext_iff]
  have firstZero:first.naturals 30=0:=by simpa [first,trivialCutAfter,Fin.ext_iff] using hz
  have firstOne:first.naturals 31=1:=by simpa [first,trivialCutAfter,Fin.ext_iff] using h1
  have firstTwo:first.naturals 29=2:=by simpa [first,trivialCutAfter,Fin.ext_iff] using h2
  have firstNat:=trivial_cut_natural_reset k s M (if lower then 1 else 0) hNat
    (by cases lower <;>simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true] <;>omega)
  have rest:=trivial_cut_natural_bounds k A tape first horizontal lower rfl hs firstHor firstLower firstPhase
    firstZero firstOne firstTwo M hM firstNat
    (by simpa [first,trivialCutAfter,Function.update_apply,Fin.ext_iff] using hCell) literal
  have time:(if lower then 22 else 21)=branchTime+17:=by cases lower <;>rfl
  constructor
  · rw [time,runFrom_add,branch];exact rest.1
  · exact sweep_fixed_prefix_naturals k A tape s M _ (by omega) literal hNat (by cases lower <;>decide)

#print axioms trivial_cut_natural_bounds
#print axioms trivial_rank_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
