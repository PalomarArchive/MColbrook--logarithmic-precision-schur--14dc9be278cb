module
public import Schur.QRNormalizeBounds
public import Schur.SubroutineReturnBounds
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.Operational
open NativeControl.Compiler QRNormalizeVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem linked_qr_normalize_natural_bounds {Q : Program}
    (e : SubroutineEmbedding normalizeProgram Q)
    (hactive:∀pc,pc≠23 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (b width src dst M steps : ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals (e.naturals 3)=width)
    (hsr:s.naturals (e.naturals 4)=src) (hds:s.naturals (e.naturals 5)=dst)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsrc:src+2*width≤M) (hdst:dst+2*width≤M)
    (hReturn:(runFrom normalizeProgram A tape
      (projectState e.toRegisterEmbedding 0 s) steps).pc=23)
    (hStatus:(runFrom normalizeProgram A tape
      (projectState e.toRegisterEmbedding 0 s) steps).status=.running) :
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^14)) ∧
    ∀r,(runFrom Q A tape s steps).naturals r≤M := by
  let p:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨chosen,hChosen,hpcChosen,hsChosen,hEnd,hPrefix⟩:=
    normalize_entry_natural_bounds A tape p b width src dst M
      rfl hs hp hw hsr hds hM (fun r=>hNat (e.naturals r)) hsrc hdst
  have heq:=active_return_time_unique A tape p 23 0 rfl chosen steps
    hpcChosen hsChosen hReturn hStatus
  subst chosen
  constructor
  · apply subroutine_prefix_naturals_bound e 23 0 rfl hactive A tape s steps
      (M^(2^14)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact hPrefix
  · exact subroutine_return_naturals_bound e 23 0 rfl hactive A tape s steps
      M hpc hStatus hNat hEnd

end SchurFormal.Operational
