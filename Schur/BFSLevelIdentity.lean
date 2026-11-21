module
public import Schur.BFSLevelIdentityCalls
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The identity branch uses literal zero filling followed by real diagonal stores. -/
theorem identity_materialisation {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 79 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let m := s.naturals 5
    let base := s.naturals 15
    let f := runFrom (levelProgram k) A tape s (8*m*m+5*m+17)
    f.pc=controlLabel k 90 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧ f.reals=s.reals ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 41≤r.val → f.naturals r=s.naturals r) ∧
      CounterFrame k s f ∧
      ∀addr,f.memory addr=
        if ∃j,j<m ∧ addr=base+(m+1)*2*j then s.reals 9
        else if base≤addr ∧ addr<base+2*m*m then s.reals 8 else s.memory addr := by
  dsimp only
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
  have hRun : runFrom (levelProgram k) A tape s (8*m*m+5*m+17)=d := by
    rw [hTime,runFrom_add A tape s (4+T₁+5) (5*m+4),
      runFrom_add A tape s (4+T₁) 5,runFrom_add A tape s 4 T₁,hA,hC]
  rw [hRun]
  have hNatural : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 41≤r.val → d.naturals r=s.naturals r :=
    fun r hr=>(hdNat r hr).trans ((hcNat r hr).trans (hbLow r hr))
  refine ⟨hdPC,hdStatus,hdPrec.trans hbPrec,hdBits.trans hbBits,hdReal.trans hbReal,hNatural,
    ⟨hNatural 58 (Or.inr (by change (41:ℕ)≤58; decide)),hNatural 59 (Or.inr (by change (41:ℕ)≤59; decide))⟩,?_⟩
  intro addr
  change d.memory addr=(if ∃j,j<m ∧ addr=base+(m+1)*2*j then s.reals 9
    else if base≤addr ∧ addr<base+2*m*m then s.reals 8 else s.memory addr)
  have hMemD := hdMemory addr
  change d.memory addr=(if ∃j,j<m ∧ addr=base+(m+1)*2*j then c.reals 9 else c.memory addr) at hMemD
  have hMemB := hbMemory addr
  change b.memory addr=(if base≤addr ∧ addr<base+2*m*m then a.reals 8 else a.memory addr) at hMemB
  rw [hMemD]
  have hReals : c.reals=s.reals := hbReal
  rw [hReals]
  by_cases hdiag : ∃j,j<m ∧ addr=base+(m+1)*2*j
  · simp only [if_pos hdiag]
  · simp only [if_neg hdiag]
    change b.memory addr=(if base≤addr ∧ addr<base+2*m*m then s.reals 8 else s.memory addr)
    exact hMemB

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
