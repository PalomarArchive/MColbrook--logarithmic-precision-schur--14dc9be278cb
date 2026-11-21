module
public import Schur.BFSLevelCounterFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def scalarBlockAfter (k : LocalSplitKernel)
    (s : MachineState (levelProgram k)) : MachineState (levelProgram k) :=
  advanceAfter k (scalarFrameAfter k (boundaryDecodeAfter k s))

/-- The scalar branch advances to the next old block without entering a numerical kernel. -/
theorem scalar_block_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 16 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hflag : s.naturals 42=0) (hsize : s.naturals 40-s.naturals 3=1) :
    runFrom (levelProgram k) A tape s 11=scalarBlockAfter k s := by
  have hDecode := boundary_decode_steps k A tape s hpc hs hz h1 hflag
  let d := boundaryDecodeAfter k s
  have hdpc : d.pc=controlLabel k 20 (by decide) := by simp [d,boundaryDecodeAfter,hsize]
  have hds : d.status=.running := hs
  have hdz : d.naturals 30=0 := by simpa [d,boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using hz
  have hd1 : d.naturals 31=1 := by simpa [d,boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using h1
  have hd2 : d.naturals 29=2 := by simpa [d,boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using h2
  have hScalar := scalarFrame_steps k A tape d hdpc hds hdz hd1 hd2
  let f := scalarFrameAfter k d
  have hfs : f.status=.running := hds
  have hfz : f.naturals 30=0 := by simpa [f,scalarFrameAfter,Function.update_apply,Fin.ext_iff] using hdz
  have hf1 : f.naturals 31=1 := by simpa [f,scalarFrameAfter,Function.update_apply,Fin.ext_iff] using hd1
  have hf2 : f.naturals 29=2 := by simpa [f,scalarFrameAfter,Function.update_apply,Fin.ext_iff] using hd2
  have hAdvance := advance_steps k A tape f rfl hfs hfz hf1 hf2
  change runFrom (levelProgram k) A tape s (4+5+2)=_
  rw [runFrom_add,runFrom_add,hDecode,hScalar,hAdvance]
  rfl

theorem scalarBlockAfter_frame (k : LocalSplitKernel)
    (s : MachineState (levelProgram k)) :
    (scalarBlockAfter k s).pc=controlLabel k 12 (by decide) ∧
      (scalarBlockAfter k s).status=s.status ∧
      (scalarBlockAfter k s).precision=s.precision ∧
      (scalarBlockAfter k s).usedBits=s.usedBits ∧
      (scalarBlockAfter k s).naturals 3=s.naturals 40 ∧
      CounterFrame k s (scalarBlockAfter k s) := by
  simp [scalarBlockAfter,advanceAfter,scalarFrameAfter,boundaryDecodeAfter,
    CounterFrame,Function.update_apply,Fin.ext_iff]

theorem scalarBlockAfter_memory (k : LocalSplitKernel)
    (s : MachineState (levelProgram k)) :
    (scalarBlockAfter k s).memory=
      Function.update s.memory (2*(s.naturals 0*s.naturals 3+s.naturals 3)+s.naturals 10)
        (s.reals 9) := by
  simp only [scalarBlockAfter,advanceAfter,scalarFrameAfter,boundaryDecodeAfter]
  congr 1
  simp [Function.update_apply,Fin.ext_iff]
  ring

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
