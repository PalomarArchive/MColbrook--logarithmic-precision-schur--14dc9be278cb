module
public import Schur.BFSLevelIdentity
public import Schur.BFSGenericFillTrace
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The identity branch uses literal zero filling followed by real diagonal stores. -/
theorem identity_no_hook (k:LocalSplitKernel) (hook:Fin ((levelProgram k).extraLabels+1))
    (hookBound:1200≤hook.val) {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 79 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i,i<8*s.naturals 5*s.naturals 5+5*s.naturals 5+17→
      (runFrom (levelProgram k) A tape s i).pc≠hook := by
  let m := s.naturals 5
  let base := s.naturals 15
  let a := identityFillSetupAfter k s
  let T₁ := 4*(2*m*m)+4
  let b := runFrom (levelProgram k) A tape a T₁
  have hA := identityFillSetup_steps k A tape s hpc hs hz h1 h2
  have haCount : a.naturals 35=2*m*m := by
    simp [a,identityFillSetupAfter,m,Function.update_apply,Fin.ext_iff]
    ring
  have haBase : a.naturals 36=base := by simp [a,identityFillSetupAfter,base]
  obtain ⟨hbPC,hbStatus,hbPrec,hbBits,hbReal,hbNat,hbCounter,hbMemory⟩ :=
    level_identity_fill_call k A tape a (2*m*m) base rfl hs haCount haBase
  change b.pc=controlLabel k 83 (by decide) at hbPC
  change b.status=.running at hbStatus
  change ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨40≤r.val→b.naturals r=a.naturals r at hbNat
  have haNat : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 41≤r.val → a.naturals r=s.naturals r := by
    intro r hr
    simp [a,identityFillSetupAfter,Function.update_apply,Fin.ext_iff]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hbLow (r : Fin ((levelProgram k).extraNaturals+3)) (hr : r.val<32 ∨ 41≤r.val) :
      b.naturals r=s.naturals r :=
    (hbNat r (by rcases hr with hr|hr; exact Or.inl hr; exact Or.inr (by omega))).trans (haNat r hr)
  have hbZero : b.naturals 30=0 := (hbLow 30 (Or.inl (by change (30:ℕ)<32; decide))).trans hz
  have hbOne : b.naturals 31=1 := (hbLow 31 (Or.inl (by change (31:ℕ)<32; decide))).trans h1
  have hbTwo : b.naturals 29=2 := (hbLow 29 (Or.inl (by change (29:ℕ)<32; decide))).trans h2
  let c := identityDiagonalSetupAfter k b
  have hC := identityDiagonalSetup_steps k A tape b hbPC hbStatus hbZero hbOne hbTwo
  have hcCount : c.naturals 35=m := by
    simpa [c,identityDiagonalSetupAfter,Function.update_apply,Fin.ext_iff,m] using
      hbLow 5 (Or.inl (by change (5:ℕ)<32; decide))
  have hcBase : c.naturals 36=base := by
    simpa [c,identityDiagonalSetupAfter,Function.update_apply,Fin.ext_iff,base] using
      hbLow 15 (Or.inl (by change (15:ℕ)<32; decide))
  have hcStride : c.naturals 37=(m+1)*2 := by
    simp [c,identityDiagonalSetupAfter,Function.update_apply,Fin.ext_iff]
    rw [hbLow 5 (Or.inl (by change (5:ℕ)<32; decide))]
  let d := runFrom (levelProgram k) A tape c (5*m+4)
  obtain ⟨hdPC,hdStatus,hdPrec,hdBits,hdReal,hdNat,hdCounter,hdMemory⟩ :=
    level_identity_diagonal_call k A tape c m base ((m+1)*2) rfl hbStatus hcCount hcBase hcStride
  have hcNat : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 41≤r.val → c.naturals r=b.naturals r := by
    intro r hr
    simp [c,identityDiagonalSetupAfter,Function.update_apply,Fin.ext_iff]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hTime : 8*m*m+5*m+17=4+T₁+5+(5*m+4) := by dsimp [T₁]; ring
  have noA:∀i,i<4→(runFrom (levelProgram k) A tape s i).pc≠hook:=by
    intro i hi;interval_cases i
    all_goals simp [runFrom,transition,hpc,hs,hz,h1,h2,naturalOperation,Fin.ext_iff] <;>omega
  have noB:=level_identity_fill_no_hook k hook hookBound A tape a (2*m*m) base rfl hs haCount haBase
  have noC:∀i,i<5→(runFrom (levelProgram k) A tape b i).pc≠hook:=by
    intro i hi;interval_cases i
    all_goals simp [runFrom,transition,hbPC,hbStatus,hbZero,hbOne,hbTwo,naturalOperation,Fin.ext_iff] <;>omega
  have noD:=level_identity_diagonal_no_hook k hook hookBound A tape c m base ((m+1)*2) rfl hbStatus hcCount hcBase hcStride
  have ab:=noHook_append A tape s (hook:Fin ((levelProgram k).extraLabels+1)) 4 T₁ noA (by rw [hA];exact noB)
  have abc:=noHook_append A tape s (hook:Fin ((levelProgram k).extraLabels+1)) (4+T₁) 5 ab (by change ∀i,i<5→(runFrom (levelProgram k) A tape (runFrom (levelProgram k) A tape s (4+T₁)) i).pc≠hook; rw [runFrom_add,hA];exact noC)
  have abcd:=noHook_append A tape s (hook:Fin ((levelProgram k).extraLabels+1)) (4+T₁+5) (5*m+4) abc (by
    have entryC:runFrom (levelProgram k) A tape s (4+T₁+5)=c:=by
      rw [runFrom_add,runFrom_add,hA];exact hC
    rw [entryC];exact noD)
  rw [hTime]
  exact abcd

theorem identity_no_descriptor {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState actualLevelProgram)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 79 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i,i<8*s.naturals 5*s.naturals 5+5*s.naturals 5+17→
      (runFrom actualLevelProgram A tape s i).pc≠4419 := by
  exact identity_no_hook actualLocalSplitKernel 4419
    (by change 1200≤4419;decide) A tape s hpc hs hz h1 h2

#print axioms identity_no_hook
#print axioms identity_no_descriptor
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
