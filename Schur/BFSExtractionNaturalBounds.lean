module
public import Schur.BFSLevelExtraction
public import Schur.BFSStructuralCopyBounds
public import Schur.BFSControlNaturalReset
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem extraction_to_cells_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (M : ℕ)
    (hpc : s.pc=controlLabel k 30 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hEnd : s.naturals 14+2*s.naturals 5*s.naturals 5≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s ((20*s.naturals 5+4)*s.naturals 5+18)).naturals r≤M) ∧
    (∀u,u≤(20*s.naturals 5+4)*s.naturals 5+18 → ∀r,
      (runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64)) := by
  let m:=s.naturals 5
  let c:=FrameStorage.blockExtractConfig (s.naturals 0) m (s.naturals 9) (s.naturals 14) (s.naturals 3)
  let first:=extractSetupAfter k s
  let T:=(20*m+4)*m+6
  let middle:=runFrom (levelProgram k) A tape first T
  have setup:=extractSetup_steps k A tape s hpc hs hz h1 h2
  have firstNat:=extract_setup_natural_reset k s M hNat
  have bounds:=level_copy_natural_bounds k A tape first c M rfl (extractSetup_copy_inputs k s hs)
    hM firstNat (by change 0+m≤m;omega)
    (by change s.naturals 14+2*m*(0+m)≤M;simpa only [Nat.zero_add] using hEnd)
  obtain ⟨midPC,midStatus,_,_,_,midFrame,_⟩:=level_copy_return_data k A tape first c rfl (extractSetup_copy_inputs k s hs)
  change middle.pc=controlLabel k 190 (by decide) at midPC
  change middle.status=.running at midStatus
  change ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨52≤r.val →
    middle.naturals r=first.naturals r at midFrame
  change (∀r,middle.naturals r≤M) ∧
    (∀u,u≤T → ∀r,(runFrom (levelProgram k) A tape first u).naturals r≤M^(2^20)) at bounds
  have firstFrame (r : Fin ((levelProgram k).extraNaturals+3))
      (hr : r.val<32 ∨52≤r.val) (h24 : r≠24) : first.naturals r=s.naturals r:=by
    simp [first,extractSetupAfter,Function.update_apply,Fin.ext_iff]
    split_ifs <;>simp_all [Fin.ext_iff] <;>omega
  have zero:middle.naturals 30=0:=by
    rw [midFrame 30 (Or.inl (by change 30<32;decide)),firstFrame 30
      (Or.inl (by change 30<32;decide)) (by intro e;have hv:=congrArg Fin.val e;change (30:ℕ)=24 at hv;omega)]
    exact hz
  have one:middle.naturals 31=1:=by
    rw [midFrame 31 (Or.inl (by change 31<32;decide)),firstFrame 31
      (Or.inl (by change 31<32;decide)) (by intro e;have hv:=congrArg Fin.val e;change (31:ℕ)=24 at hv;omega)]
    exact h1
  have phase:middle.naturals 24=0:=by
    rw [midFrame 24 (Or.inl (by change 24<32;decide))]
    simp [first,extractSetupAfter,Function.update_apply,Fin.ext_iff]
  have finish:=copy_extract_dispatch k A tape middle midPC midStatus zero phase
  have execution : runFrom (levelProgram k) A tape s ((20*m+4)*m+18)=
      {middle with pc:=controlLabel k 41 (by decide)}:=by
    rw [show (20*m+4)*m+18=11+(T+1) by dsimp [T];omega,runFrom_add,setup,runFrom_add,finish]
  have full:=prefix_naturals_append A tape s first 11 (T+1) (M^(2^64)) setup
    (sweep_fixed_prefix_naturals k A tape s M 11 hM literal hNat (by decide))
    (prefix_naturals_append A tape first middle T 1 (M^(2^64)) rfl
      (fun u hu r=>(bounds.2 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (sweep_fixed_prefix_naturals k A tape middle M 1 hM literal bounds.1 (by decide)))
  constructor
  · rw [execution];exact bounds.1
  · simpa only [show 11+(T+1)=(20*m+4)*m+18 by dsimp [T];omega] using full

#print axioms extraction_to_cells_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
