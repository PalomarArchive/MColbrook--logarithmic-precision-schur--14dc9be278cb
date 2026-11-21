module
public import Schur.OutputAssemblyBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler OutputAssemblyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem linked_output_natural_bounds {Q:Program}
    (e:SubroutineEmbedding outputProgram Q) (hactive:∀pc,pc≠250 → e.active pc)
    {inputOrder cap:ℕ} (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (b n mode qbase tbase base M steps:ℕ)
    (hn0:1≤n) (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals (e.naturals 32)=n) (hmode:s.naturals (e.naturals 33)=mode)
    (hq:s.naturals (e.naturals 34)=qbase) (ht:s.naturals (e.naturals 35)=tbase)
    (ho:s.naturals (e.naturals 36)=base)
    (hqSep:mode≠0 → qbase+2*n*n≤base) (htSep:mode≠0 → tbase+2*n*n≤base)
    (hM:4≤M) (hNat:∀r,s.naturals r≤M) (hend:base+4*(n+1)*n≤M)
    (hReturn:(runFrom outputProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=250)
    (hStatus:(runFrom outputProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running):
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^20)) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M:=by
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨chosen,hChosen,hpcChosen,hsChosen,hBits,hEnd,hPrefix⟩:=
    output_entry_natural_bounds A tape src b n mode qbase tbase base M hn0 rfl hs hp hn hmode
      hq ht ho hqSep htSep hM (fun r=>hNat (e.naturals r)) hend
  have heq:=active_return_time_unique A tape src 250 36 output_code_250 chosen steps
    hpcChosen hsChosen hReturn hStatus
  subst chosen
  constructor
  · apply subroutine_prefix_naturals_bound e 250 36 output_code_250 hactive A tape s steps
      (M^(2^20)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact hPrefix
  · exact subroutine_return_naturals_bound e 250 36 output_code_250 hactive A tape s steps
      M hpc hStatus hNat hEnd

#print axioms linked_output_natural_bounds
end SchurFormal.Operational
