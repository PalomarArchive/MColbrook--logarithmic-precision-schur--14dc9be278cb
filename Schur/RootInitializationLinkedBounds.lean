module
public import Schur.RootInitializationBounds
public import Schur.SubroutineReturnBounds
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.Operational
open RootInitializationVM NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem linked_root_initialization_natural_bounds {Q:Program}
    (e:SubroutineEmbedding rootProgram Q) (hactive:∀pc,pc≠99 → e.active pc)
    {inputOrder cap:ℕ} (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (b n basis markers cells M steps:ℕ)
    (hb:2≤b) (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals (e.naturals 32)=n) (hbase:s.naturals (e.naturals 33)=basis)
    (hm:s.naturals (e.naturals 34)=markers) (hc:s.naturals (e.naturals 35)=cells)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hstride:2*(n+1)≤M) (hend:basis+2*(n+1)*n≤M) (hcell:cells+3≤M)
    (hReturn:(runFrom rootProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=99)
    (hStatus:(runFrom rootProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running):
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^17)) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M:=by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hv:=root_initial_entry_return A tape src b n basis markers cells (src.reals 4) (src.reals 5)
    hb rfl hs hp hn hbase hm hc rfl rfl
  have hbnd:=root_entry_natural_bounds A tape src b n basis markers cells M hb rfl hs hp hn hbase hm hc
    hM (fun r=>hNat (e.naturals r)) hstride hend hcell
  have heq:=active_return_time_unique A tape src 99 35 root_code_99 (5*n+28) steps hv.2.1 hv.1.status hReturn hStatus
  subst steps
  constructor
  · apply subroutine_prefix_naturals_bound e 99 35 root_code_99 hactive A tape s _
      (M^(2^17)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact hbnd.2
  · exact subroutine_return_naturals_bound e 99 35 root_code_99 hactive A tape s _ M hpc hStatus hNat hbnd.1

#print axioms linked_root_initialization_natural_bounds
end SchurFormal.Operational
