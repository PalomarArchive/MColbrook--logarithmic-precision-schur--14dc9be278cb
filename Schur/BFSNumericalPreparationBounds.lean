module
public import Schur.BFSLevelNumericalEntryFrame
public import Schur.SubroutineReturnBounds
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem cells_to_numerical_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (b M : ℕ) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 41 (by decide)) (hs : s.status=.running)
    (hb : s.precision=some b) (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hCells : s.naturals 13+4*s.naturals 3+3≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s 38).naturals r≤M) ∧
    (∀u,u≤38 → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64)) := by
  let a := cellLoadAfter k s
  let e := midpointEmbedding k
  let src := projectState e.toRegisterEmbedding 0 a
  let middle := runFrom (levelProgram k) A tape a 4
  let resumed : MachineState (levelProgram k) := {middle with pc:=controlLabel k 53 (by decide)}
  have hLoad := cellLoad_steps k A tape s hpc hs hz h1 h2
  have aNat : ∀r,a.naturals r≤M := by
    intro r
    simp only [a,cellLoadAfter,Function.update_apply]
    split_ifs <;> first | exact hNat _ | omega
  have haHor : a.naturals 35=if horizontal then 1 else 0 := by
    simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hh
  have haTwo : realValue (a.reals 4)=2 := by
    simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hrealTwo
  have haZero : a.naturals 30=0 := by simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hz
  have haOne : a.naturals 31=1 := by simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using h1
  have haNatTwo : a.naturals 29=2 := by simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using h2
  have source := CellMidpointVM.midpoint_steps A tape src b horizontal rfl hs hb haHor haTwo
  have sourceStatus : (runFrom CellMidpointVM.midpointProgram A tape src 4).status=.running := by
    rw [source];exact hs
  have sourceNat : ∀r,(runFrom CellMidpointVM.midpointProgram A tape src 4).naturals r≤M := by
    rw [source]
    intro r
    simp only [CellMidpointVM.midpointAfter,Function.update_apply]
    split_ifs <;> first | omega | exact aNat (e.naturals r)
  have middleNat := subroutine_return_naturals_bound e 6 0 rfl (fun _ hp=>hp) A tape a 4 M
    rfl sourceStatus aNat sourceNat
  obtain ⟨hEntry,_,_⟩ := midpoint_to_numerical k A tape a b horizontal rfl hs hb haHor haTwo
    haZero haOne haNatTwo
  have hRun : runFrom (levelProgram k) A tape s 38=numericalSetupAfter k resumed := by
    change runFrom (levelProgram k) A tape s (12+26)=_
    rw [runFrom_add,hLoad,hEntry]
  constructor
  · rw [hRun]
    intro r
    simp only [numericalSetupAfter,resumed,Function.update_apply]
    split_ifs <;>exact middleNat _
  · intro u hu r
    exact (runFrom_prefix_naturals_bound A tape s M 38 hM literal hNat u hu r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms cells_to_numerical_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
