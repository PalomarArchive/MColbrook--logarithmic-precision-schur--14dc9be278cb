module
public import Schur.StridedFillBounds
public import Schur.MaskBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem linked_strided_fill_natural_bounds {Q:Program}
    (e:SubroutineEmbedding StridedFillVM.stridedFillProgram Q)
    (hactive:∀pc,pc≠10 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (count base stride M:ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running)
    (hc:s.naturals (e.naturals 3)=count) (hb:s.naturals (e.naturals 4)=base)
    (hstride:s.naturals (e.naturals 5)=stride)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:base+stride*count≤M) :
    (∀t,t≤5*count+3 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^5)) ∧
      ∀r,(runFrom Q A tape s (5*count+3)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have ns:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hr:=StridedFillVM.fill_steps A tape src count base stride rfl hs hc hb hstride
  have hStatus:(runFrom StridedFillVM.stridedFillProgram A tape src (5*count+3)).status=.running:=by
    rw [hr,(StridedFillVM.fillAfter_frame src count base stride).2.2.2];exact hs
  constructor
  · apply subroutine_prefix_naturals_bound e 10 4 rfl hactive A tape s (5*count+3)
      (M^(2^5)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact StridedFillVM.fill_prefix_naturals A tape src count base stride M
        rfl hs hc hb hstride hM ns hend
  · apply subroutine_return_naturals_bound e 10 4 rfl hactive A tape s (5*count+3)
      M hpc hStatus hNat
    rw [hr]
    exact StridedFillVM.loopAfter_naturals (StridedFillVM.setupAfter src) count base stride 0 count M
      (StridedFillVM.setupAfter_naturals src M hM ns) (by omega)
      (by rw [←hc];exact ns 3) hend

theorem linked_mask_natural_bounds {Q:Program}
    (e:SubroutineEmbedding MaskVM.maskProgram Q) (hactive:∀pc,pc≠50 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (b width base marker M:ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals (e.naturals 0)=width) (hb:s.naturals (e.naturals 3)=base)
    (hm:s.naturals (e.naturals 4)=marker)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:base+2*width*width≤M) (hmark:marker+width≤M) :
    (∀t,t≤(10*width+8)*width+7 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^10)) ∧
      ∀r,(runFrom Q A tape s ((10*width+8)*width+7)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have ns:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hr:=MaskVM.mask_steps A tape src b width base marker rfl hs hp hw hb hm
  have hStatus:(runFrom MaskVM.maskProgram A tape src ((10*width+8)*width+7)).status=.running:=by
    rw [hr,(MaskVM.maskAfter_frame src width base marker).2.2.2];exact hs
  constructor
  · apply subroutine_prefix_naturals_bound e 50 3 rfl hactive A tape s _
      (M^(2^10)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact MaskVM.mask_prefix_naturals A tape src b width base marker M
        rfl hs hp hw hb hm hM ns hend hmark
  · apply subroutine_return_naturals_bound e 50 3 rfl hactive A tape s _
      M hpc hStatus hNat
    rw [hr]
    exact MaskVM.rowsAfter_naturals (MaskVM.setupAfter src) width base marker 0 0 width M
      (MaskVM.setupAfter_naturals src M hM ns) (by omega)
      (by rw [←hw];exact ns 0) hend hmark

end SchurFormal.Operational
