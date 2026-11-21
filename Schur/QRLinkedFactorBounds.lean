module
public import Schur.QRFactorBounds
public import Schur.QRCompositeLiteralBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler QRFactorVM QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

theorem linked_qr_factor_natural_bounds {Q:Program}
    (e:SubroutineEmbedding factorProgram Q) (hactive:∀pc,pc≠1500 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (b width input rbase ubase scratch M steps:ℕ)
    (hb:2≤b) (hm0:1≤width)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals (e.naturals 48)=width) (hinput:s.naturals (e.naturals 49)=input)
    (hr:s.naturals (e.naturals 50)=rbase) (hu:s.naturals (e.naturals 51)=ubase)
    (hw:s.naturals (e.naturals 52)=scratch)
    (hi:StorageInvariant s) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hReturn:(runFrom factorProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=1500)
    (hStatus:(runFrom factorProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running) :
    (∀u,u≤steps → ∀r,(runFrom Q A tape s u).naturals r≤M^(2^64)) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have storage:=projectState_storageInvariant e.toRegisterEmbedding 0 s hi
  obtain ⟨chosen,hChosen,hpcChosen,hsChosen,hEnd,hPrefix⟩:=factor_entry_natural_bounds A tape src
    b width input rbase ubase scratch M hb hm0 hir hru hus hsmall rfl hs hp hm hinput hr hu hw storage
      hM (fun r=>hNat (e.naturals r)) hend (factor_literal_bound M hM)
      (QRUnitVM.unit_literal_bound M hM) (QRTriMaskVM.triMask_literal_bound M hM)
  have heq:=active_return_time_unique A tape src 1500 0 factor_code_1500 chosen steps
    hpcChosen hsChosen hReturn hStatus
  subst chosen
  constructor
  · apply subroutine_prefix_naturals_bound e 1500 0 factor_code_1500 hactive A tape s steps
      (M^(2^64)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact hPrefix
  · exact subroutine_return_naturals_bound e 1500 0 factor_code_1500 hactive A tape s steps
      M hpc hStatus hNat hEnd

end SchurFormal.Operational
