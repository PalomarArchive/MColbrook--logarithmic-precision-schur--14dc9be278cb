module
public import Schur.BFSLevelSuffixContext
public import Schur.MatrixMultiplyKernel
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false

inductive SuffixBuffer where
  | schur | frame | basis | newBasis | adjoint | left | raw
  deriving DecidableEq

@[expose] def suffixBase (p : SuffixData) : SuffixBuffer → ℕ
  | .schur=>p.schur | .frame=>p.frame | .basis=>p.basis | .newBasis=>p.newBasis
  | .adjoint=>p.adjoint | .left=>p.left | .raw=>p.raw

structure SuffixLayout (p : SuffixData) : Prop where
  disjoint : ∀i j,i≠j → suffixBase p i+2*p.n*p.n≤suffixBase p j ∨ suffixBase p j+2*p.n*p.n≤suffixBase p i
  scratch : ∀i,suffixBase p i+2*p.n*p.n≤p.scratch
  adjoint : p.frame+2*p.n*p.n≤p.adjoint
  markers : ∀i,p.markers+p.n≤suffixBase p i ∨ suffixBase p i+2*p.n*p.n≤p.markers
  markerScratch : p.markers+p.n≤p.scratch

theorem suffix_matrix_interval_frame {n : ℕ} (before after : ℕ → BinaryFloat)
    (base out : ℕ) (hsep : base+2*n*n≤out ∨ out+2*n*n≤base)
    (same : ∀a,a<out ∨ out+2*n*n≤a → after a=before a) :
    MultiplyVM.memoryMatrix n base after=MultiplyVM.memoryMatrix n base before := by
  funext i j
  have ha:=MultiplyVM.address_bounds (base:=base) i.isLt j.isLt
  have realOutside : MultiplyVM.address base n i.val j.val<out ∨ out+2*n*n≤MultiplyVM.address base n i.val j.val:=by omega
  have imagOutside : MultiplyVM.address base n i.val j.val+1<out ∨ out+2*n*n≤MultiplyVM.address base n i.val j.val+1:=by omega
  apply Complex.ext
  · change realValue (after (MultiplyVM.address base n i.val j.val))=_
    rw [same _ realOutside]
    rfl
  · change realValue (after (MultiplyVM.address base n i.val j.val+1))=_
    rw [same _ imagOutside]
    rfl

theorem suffix_markers_interval_frame (before after : ℕ → BinaryFloat)
    (p : SuffixData) (out : ℕ) (hsep : p.markers+p.n≤out ∨ out+2*p.n*p.n≤p.markers)
    (same : ∀a,a<out ∨ out+2*p.n*p.n≤a → after a=before a) :
    ∀j,j<p.n → after (p.markers+j)=before (p.markers+j) := by
  intro j hj
  apply same
  omega

end SchurFormal.BFSLevelVM
