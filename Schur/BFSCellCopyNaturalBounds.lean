module
public import Schur.BFSLevelCellCopy
public import Schur.BFSStructuralCopyBounds
public import Schur.BFSControlNaturalReset
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem cell_copy_setup_natural_reset (k : LocalSplitKernel)
    (s : MachineState (levelProgram k)) (M : ℕ) (hM : 2≤M)
    (hNat : ∀r,s.naturals r≤M)
    (hRoom : s.naturals 13+4*(s.naturals 3+s.naturals 6)+4≤M) :
    ∀r,(cellCopySetupAfter k s).naturals r≤M := by
  have updateBound (f : Fin ((levelProgram k).extraNaturals+3)→ℕ)
      (i : Fin ((levelProgram k).extraNaturals+3)) (v : ℕ)
      (hf : ∀r,f r≤M) (hv : v≤M) : ∀r,(Function.update f i v) r≤M := by
    intro r
    by_cases e:r=i
    · subst r;simpa using hv
    · simpa only [Function.update_of_ne e] using hf r
  dsimp only [cellCopySetupAfter]
  repeat' first | apply updateBound | exact hNat | omega

-- Uses the exact cell-copy execution and dispatcher of BFSLevelCellCopy.
theorem cells_to_first_cut_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 110 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hRoom : s.naturals 13+4*(s.naturals 3+s.naturals 6)+4≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s 68).naturals r≤M) ∧
    (∀u,u≤68 → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^128)) := by
  let c:=CellStorage.cellCopyConfig (s.naturals 13) (s.naturals 3) (s.naturals 3+s.naturals 6)
  let first:=cellCopySetupAfter k s
  let middle:=runFrom (levelProgram k) A tape first 50
  have setup:=cellCopySetup_steps k A tape s hpc hs hz h1 h2
  have firstNat:=cell_copy_setup_natural_reset k s M hM hNat hRoom
  have bounds:=level_copy_natural_bounds k A tape first c M rfl
    (cellCopySetup_copy_inputs k s hs) hM firstNat (by change 0+2≤2;decide)
    (by change s.naturals 13+4*(s.naturals 3+s.naturals 6)+2*2*(0+1)≤M;omega)
  obtain ⟨midPC,midStatus,_,_,_,midFrame,_⟩:=
    level_copy_return_data k A tape first c rfl (cellCopySetup_copy_inputs k s hs)
  change middle.pc=controlLabel k 190 (by decide) at midPC
  change middle.status=.running at midStatus
  change ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨52≤r.val →
    middle.naturals r=first.naturals r at midFrame
  change (∀r,middle.naturals r≤M) ∧
    (∀u,u≤50 → ∀r,(runFrom (levelProgram k) A tape first u).naturals r≤M^(2^20)) at bounds
  have zero:middle.naturals 30=0:=by
    rw [midFrame 30 (Or.inl (by change 30<32;decide))]
    simpa [first,cellCopySetupAfter,Function.update_apply,Fin.ext_iff] using hz
  have one:middle.naturals 31=1:=by
    rw [midFrame 31 (Or.inl (by change 31<32;decide))]
    simpa [first,cellCopySetupAfter,Function.update_apply,Fin.ext_iff] using h1
  have phase:middle.naturals 24=2:=by
    rw [midFrame 24 (Or.inl (by change 24<32;decide))]
    simp [first,cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
  have finish:=copy_cells_dispatch k A tape middle midPC midStatus zero one phase
  have execution:runFrom (levelProgram k) A tape s 68=
      {middle with pc:=controlLabel k 126 (by decide)}:=by
    change runFrom (levelProgram k) A tape s (16+50+2)=_
    rw [runFrom_add,runFrom_add,setup,finish]
  constructor
  · rw [execution];exact bounds.1
  · intro u hu r
    exact runFrom_prefix_naturals_bound A tape s M 128 hM literal hNat u (by omega) r

#print axioms cell_copy_setup_natural_reset
#print axioms cells_to_first_cut_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
