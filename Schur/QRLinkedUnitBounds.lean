module
public import Schur.QRUnitBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler QRUnitVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem linked_qr_unit_natural_bounds {Q:Program}
    (e:SubroutineEmbedding unitProgram Q) (hactive:∀pc,pc≠250 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (b width src dst:ℕ) (k:Fin width) (M steps:ℕ)
    (hb:2≤b) (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals (e.naturals 16)=width) (hsr:s.naturals (e.naturals 17)=src)
    (hds:s.naturals (e.naturals 18)=dst) (hk:s.naturals (e.naturals 19)=k.val)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsrcEnd:src+2*width+1≤M) (hdstEnd:dst+2*width+1≤M)
    (hLiteral:NativeLiteralBound unitProgram M)
    (hReturn:(runFrom unitProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=250)
    (hStatus:(runFrom unitProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running) :
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^32)) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M := by
  let p:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨chosen,hChosen,hpcChosen,hsChosen,hEnd,hPrefix⟩:=
    unit_entry_natural_bounds A tape p b width src dst k M hb rfl hs hp hw hsr hds hk
      hM (fun r=>hNat (e.naturals r)) hsrcEnd hdstEnd hLiteral
  have heq:=active_return_time_unique A tape p 250 0 unit_code_250 chosen steps
    hpcChosen hsChosen hReturn hStatus
  subst chosen
  constructor
  · apply subroutine_prefix_naturals_bound e 250 0 unit_code_250 hactive A tape s steps
      (M^(2^32)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact hPrefix
  · exact subroutine_return_naturals_bound e 250 0 unit_code_250 hactive A tape s steps
      M hpc hStatus hNat hEnd

end SchurFormal.Operational
