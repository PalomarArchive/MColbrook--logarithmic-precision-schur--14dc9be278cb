module
public import Schur.SamplerSeriesReset
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler SamplerOddVM SamplerTaylorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem linked_odd_natural_bounds {Q : Program}
    (e : SubroutineEmbedding oddProgram Q)
    (hactive : ∀ pc,pc≠17 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (b J mode M : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals (e.naturals 4)=J)
    (hmodeReg : s.naturals (e.naturals 9)=mode) (hmode : mode≤1)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hbudget : 2*J+2≤M) :
    (∀t,t≤11*J+6 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^11)) ∧
      ∀r,(runFrom Q A tape s (11*J+6)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hsrcNat:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hsrc:=odd_entry_active A tape src b hb J mode rfl hs hp hJ hmodeReg
  constructor
  · apply subroutine_prefix_naturals_bound e 17 0 rfl hactive A tape s (11*J+6)
      (M^(2^11)) hpc hsrc.2.1
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact odd_entry_prefix_naturals A tape src b J mode M rfl hs hp hb
        hJ hmodeReg hmode hM hsrcNat hbudget
  · exact subroutine_return_naturals_bound e 17 0 rfl hactive A tape s (11*J+6) M
      hpc hsrc.2.1 hNat
      (odd_entry_return_naturals A tape src b J mode M rfl hs hp hb
        hJ hmodeReg hmode hM hsrcNat hbudget)

theorem linked_taylor_natural_bounds {Q : Program}
    (e : SubroutineEmbedding taylorProgram Q)
    (hactive : ∀ pc,pc≠17 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (b J offset M : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals (e.naturals 4)=J)
    (hoffsetReg : s.naturals (e.naturals 7)=offset) (hoffset : offset≤1)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hbudget : (2*J+4)^2≤M) :
    (∀t,t≤12*J+6 → ∀r,(runFrom Q A tape s t).naturals r≤(M^2)^(2^12)) ∧
      ∀r,(runFrom Q A tape s (12*J+6)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hsrcNat:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hsrcNat2:∀r,src.naturals r≤M^2:=fun r=>
    (hsrcNat r).trans (Nat.le_self_pow (by decide) M)
  have hsrc:=taylor_entry_active A tape src b hb J offset rfl hs hp hJ hoffsetReg
  have hlinear:2*J+4≤M:=
    (Nat.le_self_pow (by decide) (2*J+4)).trans hbudget
  constructor
  · apply subroutine_prefix_naturals_bound e 17 0 rfl hactive A tape s (12*J+6)
      ((M^2)^(2^12)) hpc hsrc.2.1
    · exact fun r=>((hNat r).trans (Nat.le_self_pow (by decide) M)).trans
        (Nat.le_self_pow (by decide) (M^2))
    · exact taylor_entry_prefix_naturals A tape src b J offset M rfl hs hp hb
        hJ hoffsetReg hoffset hM hsrcNat2 hlinear
  · exact subroutine_return_naturals_bound e 17 0 rfl hactive A tape s (12*J+6) M
      hpc hsrc.2.1 hNat
      (taylor_entry_return_naturals A tape src b J offset M rfl hs hp hb
        hJ hoffsetReg hoffset hM hsrcNat hbudget)

end SchurFormal.Operational
