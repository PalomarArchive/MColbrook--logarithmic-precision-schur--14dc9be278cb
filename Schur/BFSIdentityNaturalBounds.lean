module
public import Schur.BFSIdentityCallNaturalBounds
public import Schur.BFSControlNaturalReset
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem identity_materialisation_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (M : ℕ)
    (hpc : s.pc=controlLabel k 79 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hSquare : 2*s.naturals 5*s.naturals 5≤M) (hStride : 2*(s.naturals 5+1)≤M)
    (hEnd : s.naturals 15+(s.naturals 5+1)*2*s.naturals 5≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s (8*s.naturals 5*s.naturals 5+5*s.naturals 5+17)).naturals r≤M) ∧
    (∀u,u≤8*s.naturals 5*s.naturals 5+5*s.naturals 5+17 → ∀r,
      (runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64)) := by
  let m:=s.naturals 5
  let base:=s.naturals 15
  let a:=identityFillSetupAfter k s
  let T1:=4*(2*m*m)+4
  let b:=runFrom (levelProgram k) A tape a T1
  have hA:=identityFillSetup_steps k A tape s hpc hs hz h1 h2
  have aNat:=identity_fill_setup_natural_reset k s M hNat hSquare
  have aCount:a.naturals 35=2*m*m:=by
    simp [a,identityFillSetupAfter,m,Function.update_apply,Fin.ext_iff];ring
  have aBase:a.naturals 36=base:=by simp [a,identityFillSetupAfter,base]
  obtain ⟨bpc,bs,_,_,_,bn,_,_⟩:=level_identity_fill_call k A tape a (2*m*m) base rfl hs aCount aBase
  have fill:=identity_fill_call_natural_bounds k A tape a (2*m*m) base M rfl hs aCount aBase hM aNat
    (by dsimp [base,m];nlinarith only [hEnd])
  have low (r : Fin ((levelProgram k).extraNaturals+3)) (hr : r.val<32) :
      b.naturals r=s.naturals r:=by
    rw [bn r (Or.inl hr)]
    simp [a,identityFillSetupAfter,Function.update_apply,Fin.ext_iff]
    split_ifs <;>simp_all [Fin.ext_iff] <;>omega
  have bZero:b.naturals 30=0:=(low 30 (by change 30<32;decide)).trans hz
  have bOne:b.naturals 31=1:=(low 31 (by change 31<32;decide)).trans h1
  have bTwo:b.naturals 29=2:=(low 29 (by change 29<32;decide)).trans h2
  let c:=identityDiagonalSetupAfter k b
  have hC:=identityDiagonalSetup_steps k A tape b bpc bs bZero bOne bTwo
  have cCount:c.naturals 35=m:=by
    simpa [c,identityDiagonalSetupAfter,Function.update_apply,Fin.ext_iff,m] using low 5 (by change 5<32;decide)
  have cBase:c.naturals 36=base:=by
    simpa [c,identityDiagonalSetupAfter,Function.update_apply,Fin.ext_iff,base] using low 15 (by change 15<32;decide)
  have cStride:c.naturals 37=(m+1)*2:=by
    simp [c,identityDiagonalSetupAfter,Function.update_apply,Fin.ext_iff]
    rw [low 5 (by change 5<32;decide)]
  have cNat:=identity_diagonal_setup_natural_reset k b M fill.1 (by rw [low 5 (by change 5<32;decide)];exact hStride)
  have diag:=identity_diagonal_call_natural_bounds k A tape c m base ((m+1)*2) M rfl bs
    cCount cBase cStride hM cNat hEnd
  have time : 8*m*m+5*m+17=4+(T1+(5+(5*m+4))):=by dsimp [T1];ring
  have execution : runFrom (levelProgram k) A tape s (8*m*m+5*m+17)=
      runFrom (levelProgram k) A tape c (5*m+4):=by
    rw [time,runFrom_add,hA,runFrom_add,runFrom_add,hC]
  have cPrefix : ∀u,u≤5*m+4 → ∀r,(runFrom (levelProgram k) A tape c u).naturals r≤M^(2^64):=by
    intro u hu r
    exact (diag.2 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have bPrefix:=prefix_naturals_append A tape b c 5 (5*m+4) (M^(2^64)) hC
    (sweep_fixed_prefix_naturals k A tape b M 5 hM literal fill.1 (by decide)) cPrefix
  have aPrefix:=prefix_naturals_append A tape a b T1 (5+(5*m+4)) (M^(2^64)) rfl
    (fun u hu r=>(fill.2 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide))) bPrefix
  have full:=prefix_naturals_append A tape s a 4 (T1+(5+(5*m+4))) (M^(2^64)) hA
    (sweep_fixed_prefix_naturals k A tape s M 4 hM literal hNat (by decide)) aPrefix
  constructor
  · rw [execution];exact diag.1
  · simpa only [←time] using full

#print axioms identity_materialisation_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
