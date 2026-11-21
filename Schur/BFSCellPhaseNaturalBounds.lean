module
public import Schur.BFSLevelCellPhases
public import Schur.BFSControlNaturalReset
public import Schur.StructuralPointCallBounds
public import Schur.SubroutineJumpNaturalBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem endpoint_phase_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 140 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hl : s.naturals 36=if lower then 1 else 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 4≤M) (hNat : ∀r,s.naturals r≤M)
    (hcap : s.naturals 13+4*s.naturals 38+3≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s 14).naturals r≤M) ∧
    (∀u,u≤14 → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64)) := by
  let first:=endpointSetupAfter k s
  let e:=endpointEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 first
  have setup:=endpointSetup_steps k A tape s hpc hs hz h1 h2
  have fNat : ∀r,first.naturals r≤M := by
    intro r
    simp only [first,endpointSetupAfter,Function.update_apply]
    split_ifs <;>exact hNat _
  have fHorizontal : src.naturals 3=if horizontal then 1 else 0 := by
    change first.naturals 35=_
    simpa [first,endpointSetupAfter,Function.update_apply,Fin.ext_iff] using hh
  have fLower : src.naturals 4=if lower then 1 else 0 := by
    change first.naturals 36=_
    simpa [first,endpointSetupAfter,Function.update_apply,Fin.ext_iff] using hl
  have fBase : src.naturals 5=s.naturals 13 := by
    change first.naturals 37=_;simp [first,endpointSetupAfter,Fin.ext_iff]
  have fLeader : src.naturals 6=s.naturals 38 := by
    change first.naturals 38=_;simp [first,endpointSetupAfter,Fin.ext_iff]
  have source:=CellEndpointVM.endpoint_steps A tape src (s.naturals 13) (s.naturals 38)
    horizontal lower rfl hs fHorizontal fLower fBase fLeader
  have sourcePC : (runFrom CellEndpointVM.endpointProgram A tape src 10).pc=15 := by rw [source];rfl
  have sourceStatus : (runFrom CellEndpointVM.endpointProgram A tape src 10).status=.running := by rw [source];exact hs
  have sourceReset : ∀r,(runFrom CellEndpointVM.endpointProgram A tape src 10).naturals r≤M := by
    rw [source]
    exact CellEndpointVM.endpointAfter_naturals_reset src _ _ M horizontal lower hM
      (fun r=>fNat (e.naturals r)) hcap
  have sourcePrefix:=CellEndpointVM.endpoint_prefix_naturals A tape src M hM (fun r=>fNat (e.naturals r))
  have call:=subroutine_jump_natural_bounds e 15 0 (controlLabel k 143 (by decide)) rfl (fun _ hp=>hp)
    (level_endpoint_return k) A tape first 10 M (M^(2^10)) rfl sourcePC sourceStatus
    (Nat.le_self_pow (by decide) M) fNat sourceReset sourcePrefix
  constructor
  · change ∀r,(runFrom (levelProgram k) A tape s (3+11)).naturals r≤M
    rw [runFrom_add,setup]
    exact call.1
  · exact sweep_fixed_prefix_naturals k A tape s M 14 (by omega) literal hNat (by decide)

theorem marker_phase_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 148 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hcap : s.naturals 11+s.naturals 3+s.naturals 6≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s 7).naturals r≤M) ∧
    (∀u,u≤7 → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64)) := by
  let first:=markerSetupAfter k s
  let e:=markerEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 first
  have setup:=markerSetup_steps k A tape s hpc hs hz h1 h2
  have fNat:=marker_setup_natural_reset k s M hNat
  have fBase : src.naturals 3=s.naturals 11 := by
    change first.naturals 35=_;simp [first,markerSetupAfter,Fin.ext_iff]
  have fStart : src.naturals 4=s.naturals 3 := by
    change first.naturals 36=_;simp [first,markerSetupAfter,Fin.ext_iff]
  have fRank : src.naturals 5=s.naturals 6 := by
    change first.naturals 37=_;simp [first,markerSetupAfter,Fin.ext_iff]
  have source:=MarkerStoreVM.marker_steps A tape src _ _ _ rfl hs fBase fStart fRank
  have sourcePC : (runFrom MarkerStoreVM.markerProgram A tape src 3).pc=3 := by rw [source];rfl
  have sourceStatus : (runFrom MarkerStoreVM.markerProgram A tape src 3).status=.running := by rw [source];exact hs
  have sourceReset : ∀r,(runFrom MarkerStoreVM.markerProgram A tape src 3).naturals r≤M := by
    rw [source]
    exact MarkerStoreVM.markerAfter_naturals_reset src _ _ _ M (fun r=>fNat (e.naturals r)) hcap
  have sourcePrefix : ∀u,u≤3 → ∀r,(runFrom MarkerStoreVM.markerProgram A tape src u).naturals r≤M^(2^3) := by
    intro u hu r
    exact runFrom_prefix_naturals_bound A tape src M 3 hM (by
      intro pc dst value next code
      fin_cases pc <;>simp [MarkerStoreVM.markerProgram] at code)
      (fun r=>fNat (e.naturals r)) u hu r
  have call:=subroutine_jump_natural_bounds e 3 0 (controlLabel k 151 (by decide)) rfl (fun _ hp=>hp)
    (level_marker_return k) A tape first 3 M (M^(2^3)) rfl sourcePC sourceStatus
    (Nat.le_self_pow (by decide) M) fNat sourceReset sourcePrefix
  constructor
  · change ∀r,(runFrom (levelProgram k) A tape s (3+4)).naturals r≤M
    rw [runFrom_add,setup]
    exact call.1
  · exact sweep_fixed_prefix_naturals k A tape s M 7 hM literal hNat (by decide)

#print axioms endpoint_phase_natural_bounds
#print axioms marker_phase_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
