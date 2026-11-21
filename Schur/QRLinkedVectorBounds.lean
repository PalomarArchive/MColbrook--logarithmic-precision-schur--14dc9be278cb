module
public import Schur.QRNormBounds
public import Schur.QRReverseBounds
public import Schur.QRAxpyBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem linked_qr_norm_natural_bounds {Q : Program}
    (e : SubroutineEmbedding QRNormVM.normProgram Q) (hactive : ∀ pc,pc≠16 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState Q) (b width base M : ℕ) (hb : 2≤b)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals (e.naturals 3)=width) (hbase : s.naturals (e.naturals 4)=base)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : base+2*width+1≤M) :
    (∀ t,t≤11*width+6 → ∀ r,(runFrom Q A tape s t).naturals r≤M^(2^11)) ∧
      ∀ r,(runFrom Q A tape s (11*width+6)).naturals r≤M := by
  let src := projectState e.toRegisterEmbedding 0 s
  have bound := QRNormVM.norm_entry_natural_bounds A tape src b width base M
    rfl hs hp hw hbase hM (fun r => hNat (e.naturals r)) hend
  have ret := QRNormVM.norm_evaluate_entry A tape src b width base hb rfl hs hp hw hbase
  constructor
  · apply subroutine_prefix_naturals_bound e 16 0 rfl hactive A tape s (11*width+6)
      (M^(2^11)) hpc ret.2.1
    · exact fun r => (hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact bound.2
  · exact subroutine_return_naturals_bound e 16 0 rfl hactive A tape s (11*width+6)
      M hpc ret.2.1 hNat bound.1

theorem linked_qr_reverse_natural_bounds {Q : Program}
    (e : SubroutineEmbedding QRReverseVM.reverseProgram Q) (hactive : ∀ pc,pc≠25 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState Q) (b width src srcStride dst dstStride mode M : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals (e.naturals 3)=width) (hsrc : s.naturals (e.naturals 4)=src)
    (hss : s.naturals (e.naturals 5)=srcStride) (hdst : s.naturals (e.naturals 6)=dst)
    (hds : s.naturals (e.naturals 7)=dstStride) (hmode : s.naturals (e.naturals 8)=mode)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M)
    (hsrcEnd : src+srcStride*width+1≤M) (hdstEnd : dst+dstStride*width+1≤M) :
    (∀ t,t≤QRReverseVM.reverseCost mode*width+5 → ∀ r,(runFrom Q A tape s t).naturals r≤M^(2^16)) ∧
      ∀ r,(runFrom Q A tape s (QRReverseVM.reverseCost mode*width+5)).naturals r≤M := by
  let p := projectState e.toRegisterEmbedding 0 s
  have bound := QRReverseVM.reverse_entry_natural_bounds A tape p b width src srcStride dst dstStride mode M
    rfl hs hp hw hsrc hss hdst hds hmode hM (fun r => hNat (e.naturals r)) hsrcEnd hdstEnd
  have ret := QRReverseVM.reverse_entry_return A tape p b width src srcStride dst dstStride mode
    rfl hs hp hw hsrc hss hdst hds hmode
  constructor
  · apply subroutine_prefix_naturals_bound e 25 0 rfl hactive A tape s _
      (M^(2^16)) hpc ret.2.1
    · exact fun r => (hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact bound.2
  · exact subroutine_return_naturals_bound e 25 0 rfl hactive A tape s _
      M hpc ret.2.1 hNat bound.1

theorem linked_qr_axpy_natural_bounds {Q : Program}
    (e : SubroutineEmbedding QRAxpyVM.axpyProgram Q) (hactive : ∀ pc,pc≠40 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState Q) (b width wb ws yb ys ob os M : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals (e.naturals 3)=width) (hwb : s.naturals (e.naturals 4)=wb)
    (hws : s.naturals (e.naturals 5)=ws) (hyb : s.naturals (e.naturals 6)=yb)
    (hys : s.naturals (e.naturals 7)=ys) (hob : s.naturals (e.naturals 8)=ob)
    (hos : s.naturals (e.naturals 9)=os)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M)
    (hwbEnd : wb+ws*width+1≤M) (hybEnd : yb+ys*width+1≤M) (hobEnd : ob+os*width+1≤M) :
    (∀ t,t≤25*width+4 → ∀ r,(runFrom Q A tape s t).naturals r≤M^(2^25)) ∧
      ∀ r,(runFrom Q A tape s (25*width+4)).naturals r≤M := by
  let p := projectState e.toRegisterEmbedding 0 s
  have bound := QRAxpyVM.axpy_entry_natural_bounds A tape p b width wb ws yb ys ob os M
    rfl hs hp hw hwb hws hyb hys hob hos hM (fun r => hNat (e.naturals r)) hwbEnd hybEnd hobEnd
  have ret := QRAxpyVM.axpy_entry_return A tape p b width wb ws yb ys ob os
    rfl hs hp hw hwb hws hyb hys hob hos
  constructor
  · apply subroutine_prefix_naturals_bound e 40 0 rfl hactive A tape s (25*width+4)
      (M^(2^25)) hpc ret.2.1
    · exact fun r => (hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact bound.2
  · exact subroutine_return_naturals_bound e 40 0 rfl hactive A tape s (25*width+4)
      M hpc ret.2.1 hNat bound.1

end SchurFormal.Operational
