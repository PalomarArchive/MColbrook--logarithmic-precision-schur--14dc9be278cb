module
public import Schur.QRDotBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem linked_qr_dot_natural_bounds {Q : Program}
    (e : SubroutineEmbedding QRDotVM.dotProgram Q) (hactive : ∀ pc,pc≠60 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState Q) (b width left right M : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals (e.naturals 0)=width) (hl : s.naturals (e.naturals 3)=left)
    (hr : s.naturals (e.naturals 4)=right) (hm : 1≤width)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : right+2*width*width≤M) :
    (∀ t,t≤24*width+9 → ∀ r,(runFrom Q A tape s t).naturals r≤M^(2^24)) ∧
      ∀ r,(runFrom Q A tape s (24*width+9)).naturals r≤M := by
  let p := projectState e.toRegisterEmbedding 0 s
  have bound := QRDotVM.dot_entry_natural_bounds A tape p b width left right M
    rfl hs hp hw hl hr hm hM (fun r => hNat (e.naturals r)) hend
  have ret := QRDotVM.dot_evaluate_entry A tape p b width left right rfl hs hp hw hl hr
  constructor
  · apply subroutine_prefix_naturals_bound e 60 0 rfl hactive A tape s (24*width+9)
      (M^(2^24)) hpc ret.2.1
    · exact fun r => (hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact bound.2
  · exact subroutine_return_naturals_bound e 60 0 rfl hactive A tape s (24*width+9)
      M hpc ret.2.1 hNat bound.1

end SchurFormal.Operational
