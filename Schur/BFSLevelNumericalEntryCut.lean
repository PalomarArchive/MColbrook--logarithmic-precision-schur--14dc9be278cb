module
public import Schur.BFSLevelNumericalEntry
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The argument-preparation prefix keeps the actual compact block and all
outer controls. Only endpoint and midpoint scratch registers are altered. -/
theorem cells_to_numerical_public_cut {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState (levelProgram k)) (b : ℕ) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 41 (by decide)) (hs : s.status=.running)
    (hb : s.precision=some b) (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let f := runFrom (levelProgram k) A tape s 38
    f.reals 5=f.reals 160 := by
  dsimp only
  let a := cellLoadAfter k s
  let middle := runFrom (levelProgram k) A tape a 4
  let resumed : MachineState (levelProgram k) := {middle with pc:=controlLabel k 53 (by decide)}
  have hLoad := cellLoad_steps k A tape s hpc hs hz h1 h2
  have haHor : a.naturals 35=if horizontal then 1 else 0 := by
    simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hh
  have haTwo : realValue (a.reals 4)=2 := by
    simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hrealTwo
  have haZero : a.naturals 30=0 := by
    simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hz
  have haOne : a.naturals 31=1 := by
    simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using h1
  have haNatTwo : a.naturals 29=2 := by
    simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using h2
  obtain ⟨_,_,hMemory,_,_,hNat,hReal,_⟩ :=
    level_midpoint_frame k A tape a b horizontal rfl hs hb haHor haTwo
  obtain ⟨hEntry,_,_⟩ := midpoint_to_numerical k A tape a b horizontal
    rfl hs hb haHor haTwo haZero haOne haNatTwo
  have hRun : runFrom (levelProgram k) A tape s 38=numericalSetupAfter k resumed := by
    change runFrom (levelProgram k) A tape s (12+26)=_
    rw [runFrom_add,hLoad,hEntry]
  rw [hRun]
  simp [numericalSetupAfter,resumed,Function.update_apply,Fin.ext_iff]

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
