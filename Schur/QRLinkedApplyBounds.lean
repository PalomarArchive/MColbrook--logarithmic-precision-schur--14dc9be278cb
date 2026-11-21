module
public import Schur.QRApplyBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
open SchurFormal.QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem linked_qr_apply_natural_bounds {Q : Program}
    (e : SubroutineEmbedding applyProgram Q) (hactive : ∀ pc,pc≠400 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState Q) (b width w y work M : ℕ) (hb : 2≤b)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals (e.naturals 32)=width) (hw : s.naturals (e.naturals 33)=w)
    (hy : s.naturals (e.naturals 34)=y) (hwork : s.naturals (e.naturals 35)=work)
    (hlayout : ApplyLayout width w y work) (hstorage : StorageInvariant s)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : applyWorkspaceEnd width work+1≤M) :
    (∀ t,t≤104*width+78 → ∀ r,(runFrom Q A tape s t).naturals r≤M^(2^32)) ∧
      ∀ r,(runFrom Q A tape s (104*width+78)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have storage:=projectState_storageInvariant e.toRegisterEmbedding 0 s hstorage
  have bounds:=apply_entry_natural_bounds A tape src b width w y work M hb
    rfl hs hp hm hw hy hwork hlayout storage hM (fun r=>hNat (e.naturals r)) hend
  have ret:=apply_entry_return A tape src b width w y work hb
    rfl hs hp hm hw hy hwork hlayout storage
  constructor
  · apply subroutine_prefix_naturals_bound e 400 0 apply_code_400 hactive A tape s (104*width+78)
      (M^(2^32)) hpc ret.context.status
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact bounds.1
  · exact subroutine_return_naturals_bound e 400 0 apply_code_400 hactive A tape s (104*width+78)
      M hpc ret.context.status hNat bounds.2

end SchurFormal.Operational
