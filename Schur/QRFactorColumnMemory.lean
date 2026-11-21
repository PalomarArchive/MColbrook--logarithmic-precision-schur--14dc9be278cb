module
public import Schur.QRFactorColumnControl
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.QRApplyVM SchurFormal.QRAxpyVM
open SchurFormal.MultiplyVM SchurFormal.QRReverseVM WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def factorMemoryMatrix (width : ℕ) (memory : ℕ→BinaryFloat) (base : ℕ) :
    Matrix (Fin width) (Fin width) ℂ :=
  fun i j => memoryComplex memory base width i.val j.val

theorem factor_column_component_bounds (width base j k c : ℕ)
    (hj : j<width) (hk : k<width) (hc : c<2) :
    base≤base+2*j+2*width*k+c ∧ base+2*j+2*width*k+c<base+2*width*width := by
  obtain ⟨hlo,hhi⟩ := address_bounds (base:=base) hk hj
  have he : base+2*j+2*width*k=address base width k j := by unfold address;ring
  rw [he]
  omega

theorem factor_column_vector (width base : ℕ) (memory : ℕ→BinaryFloat) (j : Fin width) :
    axpyBufferVector width memory (base+2*j.val) (2*width)=
      qrColumn (factorMemoryMatrix width memory base) j := by
  ext i
  have he : base+2*j.val+2*width*i.val=address base width i.val j.val := by unfold address;ring
  simp only [axpyBufferVector,ofLp_toLp,axpyComplexAt,reverseComplexAt,qrColumn,
    factorMemoryMatrix,Matrix.col,memoryComplex,he]
  rfl

theorem factor_apply_layout (width base scratch j : ℕ) (hm : 1≤width)
    (hb : base+2*width*width+2*width≤scratch) (hj : j<width) :
    ApplyLayout width (factorWBase width scratch) (base+2*j) (factorApplyWork width scratch) := by
  constructor
  · exact hm
  · unfold factorWBase
    omega
  · unfold factorWBase factorApplyWork
    omega

theorem factor_frame_other_entry (width base work : ℕ) (initial current : ℕ→BinaryFloat)
    (j l i : Fin width) (hjl : l≠j)
    (hwork : base+2*width*width≤work)
    (hf : ApplyMemoryFrame width (base+2*j.val) work initial current) :
    factorMemoryMatrix width current base i l=factorMemoryMatrix width initial base i l := by
  have hb := address_bounds (base:=base) i.isLt l.isLt
  have different (c c' k : ℕ) (hc : c<2) (hc' : c'<2) (hk : k<width) :
      address base width i.val l.val+c≠base+2*j.val+2*width*k+c' := by
    intro he
    have ha : base+2*j.val+2*width*k=address base width k j.val := by unfold address;ring
    rw [ha] at he
    have hi := address_component_injective l.isLt j.isLt hc hc' he
    exact hjl (Fin.ext hi.2.1)
  have keep0 : current (address base width i.val l.val)=initial (address base width i.val l.val) := by
    apply hf _ (Or.inl (by omega))
    intro k hk
    exact ⟨by simpa using different 0 0 k (by decide) (by decide) hk,
      by simpa using different 0 1 k (by decide) (by decide) hk⟩
  have keep1 : current (address base width i.val l.val+1)=initial (address base width i.val l.val+1) := by
    apply hf _ (Or.inl (by omega))
    intro k hk
    exact ⟨by simpa using different 1 0 k (by decide) (by decide) hk,
      by simpa using different 1 1 k (by decide) (by decide) hk⟩
  unfold factorMemoryMatrix memoryComplex
  rw [keep0,keep1]

theorem factor_frame_w_vector (width base work w : ℕ) (initial current : ℕ→BinaryFloat)
    (j : Fin width) (hmat : base+2*width*width≤w) (hw : w+2*width≤work)
    (hf : ApplyMemoryFrame width (base+2*j.val) work initial current) :
    axpyBufferVector width current w 2=axpyBufferVector width initial w 2 := by
  have keep (i : Fin width) (c : ℕ) (hc : c<2) :
      current (w+2*i.val+c)=initial (w+2*i.val+c) := by
    have hi : w+2*i.val+c<work := by omega
    apply hf _ (Or.inl hi)
    intro k hk
    have h0 := factor_column_component_bounds width base j.val k 0 j.isLt hk (by decide)
    have h1 := factor_column_component_bounds width base j.val k 1 j.isLt hk (by decide)
    constructor <;> omega
  ext i
  apply Complex.ext
  · exact congrArg realValue (by simpa using keep i 0 (by decide))
  · exact congrArg realValue (keep i 1 (by decide))

theorem factor_frame_outside (width base work : ℕ) (initial current : ℕ→BinaryFloat)
    (j : Fin width) (a : ℕ)
    (ha : a<base ∨ base+2*width*width≤a)
    (hwork : a<work ∨ applyWorkspaceEnd width work≤a)
    (hf : ApplyMemoryFrame width (base+2*j.val) work initial current) :
    current a=initial a := by
  apply hf a hwork
  intro k hk
  have h0 := factor_column_component_bounds width base j.val k 0 j.isLt hk (by decide)
  have h1 := factor_column_component_bounds width base j.val k 1 j.isLt hk (by decide)
  constructor <;> omega

end SchurFormal.QRFactorVM
