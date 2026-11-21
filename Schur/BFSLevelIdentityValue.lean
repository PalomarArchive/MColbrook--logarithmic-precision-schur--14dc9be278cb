module
public import Schur.BFSLevelIdentity
public import Schur.BFSIdentityMemory
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational MultiplyVM
set_option backward.isDefEq.respectTransparency false
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem identity_materialisation_value {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 79 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hzero : realValue (s.reals 8)=0) (hone : realValue (s.reals 9)=1) :
    let m := s.naturals 5
    let base := s.naturals 15
    let f := runFrom (levelProgram k) A tape s (8*m*m+5*m+17)
    f.pc=controlLabel k 90 (by decide) ∧ f.status=.running ∧
      memoryMatrix m base f.memory=1 ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧ f.reals=s.reals ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 41≤r.val → f.naturals r=s.naturals r) ∧
      CounterFrame k s f ∧
      ∀addr,addr<base ∨ base+2*m*m≤addr → f.memory addr=s.memory addr := by
  dsimp only
  obtain ⟨hPC,hStatus,hPrecision,hBits,hReals,hNat,hCounter,hMemory⟩ :=
    identity_materialisation k A tape s hpc hs hz h1 h2
  let f := runFrom (levelProgram k) A tape s (8*s.naturals 5*s.naturals 5+5*s.naturals 5+17)
  have hMem : f.memory=identityMemory s.memory (s.naturals 15) (s.naturals 5) (s.reals 8) (s.reals 9) :=
    funext hMemory
  refine ⟨hPC,hStatus,?_,hPrecision,hBits,hReals,hNat,hCounter,?_⟩
  · rw [hMem]
    exact identityMemory_matrix s.memory (s.naturals 15) (s.reals 8) (s.reals 9) hzero hone
  · intro addr haddr
    rw [hMem]
    exact identityMemory_outside s.memory (s.naturals 15) (s.naturals 5) addr (s.reals 8) (s.reals 9) haddr

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
