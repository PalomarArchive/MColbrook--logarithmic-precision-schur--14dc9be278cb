module
public import Schur.CheckedNewtonBoundedKernel
public section
namespace SchurFormal.Operational
open SchurFormal.CheckedNewtonVM SchurFormal.QRFactorVM SchurFormal.QRApplyVM
open SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem linked_checked_newton_natural_bounds {Q:Program}
    (e:SubroutineEmbedding newtonProgram Q) (hactive:∀pc,pc≠2499→e.active pc)
    {n cap m:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (b ybase rbase ubase xbase scratch N:ℕ) (R:ℝ)
    (hb:2≤b) (hm:1≤m)
    (hyr:ybase+2*m*m≤rbase) (hru:rbase+2*m*m≤ubase)
    (hus:ubase+2*m*m+2*m≤scratch) (hux:ubase+2*m*m≤xbase)
    (hsmall:(m:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (horder:s.naturals (e.naturals 96)=m) (hy:s.naturals (e.naturals 97)=ybase)
    (hr:s.naturals (e.naturals 98)=rbase) (hu:s.naturals (e.naturals 99)=ubase)
    (hx:s.naturals (e.naturals 100)=xbase) (hw:s.naturals (e.naturals 101)=scratch)
    (hN:s.naturals (e.naturals 102)=N)
    (hlo:realValue (s.reals (e.reals 32))=-(R^100/4))
    (hhi:realValue (s.reals (e.reals 33))=R^100/4)
    (storage:StorageInvariant s) (M steps:ℕ) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hYcap:ybase+2*m*m+1≤M) (hRcap:rbase+2*m*m+1≤M)
    (hUcap:ubase+2*m*m+1≤M) (hXcap:xbase+2*m*m+1≤M)
    (hroom:applyWorkspaceEnd m (factorApplyWork m scratch)+1≤M)
    (hReturn:(runFrom newtonProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=2499)
    (hStatus:(runFrom newtonProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running) :
    (∀u,u≤steps→∀r,(runFrom Q A tape s u).naturals r≤M^(2^64)) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have sourceStore:=projectState_storageInvariant e.toRegisterEmbedding 0 s storage
  obtain ⟨chosen,hChosen,ret,outside,endNat,through⟩:=newton_entry_all_paths_bounded A tape src b
    ybase rbase ubase xbase scratch N R hb hm hyr hru hus hux hsmall
    rfl hs hp horder hy hr hu hx hw hN hlo hhi sourceStore M hM (fun r=>hNat (e.naturals r))
    hYcap hRcap hUcap hXcap hroom
  have heq:=active_return_time_unique A tape src 2499 0 newton_program_return chosen steps
    ret.pc ret.status hReturn hStatus
  subst chosen
  constructor
  · apply subroutine_prefix_naturals_bound e 2499 0 newton_program_return hactive A tape s steps
      (M^(2^64)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact through
  · exact subroutine_return_naturals_bound e 2499 0 newton_program_return hactive A tape s steps
      M hpc hStatus hNat endNat

#print axioms linked_checked_newton_natural_bounds
end SchurFormal.Operational
