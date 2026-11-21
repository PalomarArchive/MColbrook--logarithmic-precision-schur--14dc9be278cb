module
public import Schur.LocalSplitSamplerPrepare
public import Schur.LocalSplitNaturalResources
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem split_sampler_prepare_natural_reset {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (b:ℕ) (p:SplitData) (used r M:ℕ)
    (hpc:s.pc=130) (ctx:SplitThresholdContext s b p used)
    (hr:s.naturals 132=r) (hrank:r≤p.m)
    (res:SplitNaturalResources p M) (hNat:∀i,s.naturals i≤M) :
    ∀i,(runFrom splitProgram A tape s 12).naturals i≤M := by
  have countBound:p.m*r≤M:=by
    have mul:=Nat.mul_le_mul_left p.m hrank
    have room:=res.reserve
    nlinarith
  have mBound:p.m≤M:=by rw [←ctx.order];exact hNat 128
  have rBound:r≤M:=by rw [←hr];exact hNat 132
  intro i
  simp [runFrom,transition,hpc,ctx.status,ctx.zero,ctx.order,hr,naturalOperation,Function.update_apply]
  split_ifs <;> first | exact hNat _ | exact countBound | exact mBound | exact rBound

theorem split_sampler_prepare_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (b:ℕ) (p:SplitData) (used r M:ℕ)
    (hpc:s.pc=130) (ctx:SplitThresholdContext s b p used)
    (hr:s.naturals 132=r) (hrank:r≤p.m)
    (res:SplitNaturalResources p M) (hNat:∀i,s.naturals i≤M) :
    (∀i,(runFrom splitProgram A tape s 12).naturals i≤M) ∧
    (∀u,u≤12→∀i,(runFrom splitProgram A tape s u).naturals i≤M^(2^64)) :=
  ⟨split_sampler_prepare_natural_reset A tape s b p used r M hpc ctx hr hrank res hNat,
    split_fixed_prefix A tape s M 12 res.literals hNat (by decide)⟩

#print axioms split_sampler_prepare_natural_reset
#print axioms split_sampler_prepare_natural_bounds
end SchurFormal.LocalSplitVM
