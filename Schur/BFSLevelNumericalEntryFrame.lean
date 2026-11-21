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
theorem cells_to_numerical_frame {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState (levelProgram k)) (b : ℕ) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 41 (by decide)) (hs : s.status=.running)
    (hb : s.precision=some b) (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let f := runFrom (levelProgram k) A tape s 38
    f.memory=Function.update s.memory (s.naturals 26) (s.reals 12) ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),
        (r.val<32 ∨ 52 ≤ r.val) → r.val<64 → f.naturals r=s.naturals r) ∧
      ∀r : Fin (levelProgram k).realRegisters,
        (r.val=4 ∨ 6 ≤ r.val) → r.val<32 → f.reals r=s.reals r := by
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
  refine ⟨?_,?_,?_⟩
  · have h26 := hNat 26 (Or.inl (by change 26<32;decide))
    have h12 := hReal 12 (by intro heq;have hv:=congrArg Fin.val heq;change (12:ℕ)=5 at hv;omega)
    change middle.naturals 26=a.naturals 26 at h26
    change middle.reals 12=a.reals 12 at h12
    simp only [numericalSetupAfter,resumed,Function.update_idem]
    rw [hMemory,h26,h12]
    simp [a,cellLoadAfter,Function.update_apply,Fin.ext_iff]
  · intro r hr h64
    have hMid := hNat r (by rcases hr with hr | hr; exact Or.inl hr; exact Or.inr (by omega))
    change middle.naturals r=a.naturals r at hMid
    have hNot (j : ℕ) (hj : 64 ≤ j) (hj' : j<256) : r≠⟨j,hj'⟩ := by
      intro heq; have hv:=congrArg Fin.val heq; change r.val=j at hv; omega
    have hSmall (j : ℕ) (hj : j=32 ∨ j=33 ∨ j=34 ∨ j=35) (hj' : j<256) :
        r≠⟨j,hj'⟩ := by
      intro heq; have hv:=congrArg Fin.val heq; change r.val=j at hv; omega
    have hSetupNat : (numericalSetupAfter k resumed).naturals r=middle.naturals r := by
      simp [numericalSetupAfter,resumed,Function.update_apply,Fin.ext_iff]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    rw [hSetupNat,hMid]
    simp [a,cellLoadAfter,Function.update_apply,Fin.ext_iff]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

  · intro r hr h32
    have h5 : r≠5 := by
      intro heq; have hv:=congrArg Fin.val heq; change r.val=5 at hv; omega
    have hMid := hReal r h5
    change middle.reals r=a.reals r at hMid
    have hSetupReal : (numericalSetupAfter k resumed).reals r=middle.reals r := by
      simp [numericalSetupAfter,resumed,Function.update_apply,Fin.ext_iff]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    rw [hSetupReal,hMid]
    have hLow (j : Fin (levelProgram k).realRegisters) (hj : j.val<4) : r≠j := by
      intro heq; have hv:=congrArg Fin.val heq; omega
    simp only [a,cellLoadAfter,
      Function.update_of_ne (hLow 0 (by change 0<4;decide)),
      Function.update_of_ne (hLow 1 (by change 1<4;decide)),
      Function.update_of_ne (hLow 2 (by change 2<4;decide)),
      Function.update_of_ne (hLow 3 (by change 3<4;decide))]

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
