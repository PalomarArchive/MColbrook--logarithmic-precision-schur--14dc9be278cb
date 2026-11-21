module
public import Schur.InverseQRBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler InverseQRVM QRFactorVM QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

theorem linked_inverse_qr_natural_bounds {Q:Program}
    (e:SubroutineEmbedding inverseProgram Q) (hactive:∀pc,pc≠2100 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (b width input rbase ubase xbase scratch M steps:ℕ)
    (hb:2≤b) (hm0:1≤width)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals (e.naturals 64)=width) (hi:s.naturals (e.naturals 65)=input)
    (hr:s.naturals (e.naturals 66)=rbase) (hu:s.naturals (e.naturals 67)=ubase)
    (hx:s.naturals (e.naturals 68)=xbase) (ht:s.naturals (e.naturals 69)=scratch)
    (storage:StorageInvariant s) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hX:xbase+2*width*width≤M)
    (hReturn:(runFrom inverseProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=2100)
    (hStatus:(runFrom inverseProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running) :
    (∀u,u≤steps → ∀r,(runFrom Q A tape s u).naturals r≤M^(2^64)) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hStorage:=projectState_storageInvariant e.toRegisterEmbedding 0 s storage
  obtain ⟨chosen,hChosen,hpcChosen,hsChosen,hEnd,hPrefix⟩:=inverse_entry_natural_bounds A tape src
    b width input rbase ubase xbase scratch M hb hm0 hir hru hus hsmall rfl hs hp hw hi hr hu hx ht
      hStorage hM (fun r=>hNat (e.naturals r)) hend hX
  have heq:=active_return_time_unique A tape src 2100 0 inverse_code_2100 chosen steps
    hpcChosen hsChosen hReturn hStatus
  subst chosen
  constructor
  · apply subroutine_prefix_naturals_bound e 2100 0 inverse_code_2100 hactive A tape s steps
      (M^(2^64)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact hPrefix
  · exact subroutine_return_naturals_bound e 2100 0 inverse_code_2100 hactive A tape s steps
      M hpc hStatus hNat hEnd

end SchurFormal.Operational
