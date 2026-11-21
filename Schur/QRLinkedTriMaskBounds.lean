module
public import Schur.QRTriangularMaskBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler QRTriMaskVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem linked_qr_triMask_natural_bounds {Q:Program}
    (e:SubroutineEmbedding triMaskProgram Q) (hactive:∀pc,pc≠150 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (b width base marker t M:ℕ)
    (hb:2≤b) (ht:t≤width) (hsep:base+2*width*width≤marker)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals (e.naturals 16)=width) (hbase:s.naturals (e.naturals 17)=base)
    (hm:s.naturals (e.naturals 18)=marker) (htReg:s.naturals (e.naturals 19)=t)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:marker+width+1≤M) (hLiteral:NativeLiteralBound triMaskProgram M) :
    (∀u,u≤10*width^2+12*width+4*t+38 → ∀r,(runFrom Q A tape s u).naturals r≤M^(2^16)) ∧
      ∀r,(runFrom Q A tape s (10*width^2+12*width+4*t+38)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have bounds:=triMask_entry_natural_bounds A tape src b width base marker t M hb ht hsep
    rfl hs hp hw hbase hm htReg hM (fun r=>hNat (e.naturals r)) hend hLiteral
  have ret:=triMask_entry_return A tape src b width base marker t hb ht hsep
    rfl hs hp hw hbase hm htReg
  constructor
  · apply subroutine_prefix_naturals_bound e 150 0 triMask_code_150 hactive A tape s _
      (M^(2^16)) hpc ret.context.status
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact bounds.2
  · exact subroutine_return_naturals_bound e 150 0 triMask_code_150 hactive A tape s _
      M hpc ret.context.status hNat bounds.1

end SchurFormal.Operational
