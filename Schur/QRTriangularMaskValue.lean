module

public import Schur.MaskMemory
public import Schur.QRMaskedStep

public section
namespace SchurFormal.QRTriMaskVM
open SchurFormal.Operational SchurFormal.MaskVM SchurFormal.SubdivisionValue SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def prefixMarkers (t i : ℕ) : Bool := decide (i ≤ t)

theorem scanLeader_prefix (t i : ℕ) : scanLeader (prefixMarkers t) (i+1)=min i t := by
  induction i with
  | zero => simp [scanLeader,prefixMarkers]
  | succ i ih =>
    rw [scanLeader]
    by_cases hi : i+1 ≤ t
    · simp [prefixMarkers,hi,ih,min_eq_left hi]
    · have ht0 : t ≤ i := by omega
      have ht1 : t ≤ i+1 := by omega
      simp [prefixMarkers,hi,ih,min_eq_right ht0,min_eq_right ht1]

theorem maskAfter_prefix_entry (s : MachineState maskProgram) (width base marker t : ℕ)
    (hsep : marker+width ≤ base ∨ base+2*width*width ≤ marker)
    (hmarkers : ∀ j < width,(realValue (s.memory (marker+j))=0 ↔ prefixMarkers t j=false))
    (i j : Fin width) :
    memoryComplex (maskAfter s width base marker).memory base width i.val j.val=
      if j.val < t ∧ j.val < i.val then 0 else memoryComplex s.memory base width i.val j.val := by
  have hv := rowsAfter_entries (setupAfter s) width base marker 0 width i.val j.val
    (prefixMarkers t) (by omega) j.isLt hsep hmarkers
  rw [scanLeader_prefix] at hv
  simpa only [maskAfter,returnAfter,scanLeader,setupAfter,Nat.zero_le,Nat.zero_add,i.isLt,true_and,lt_min_iff,and_comm] using hv

theorem mask_program_prefix {n cap width : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState maskProgram) (b base marker t : ℕ)
    (C : Matrix (Fin width) (Fin width) ℂ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 0=width) (hbase : s.naturals 3=base) (hmarker : s.naturals 4=marker)
    (hsep : marker+width ≤ base ∨ base+2*width*width ≤ marker)
    (hmarkers : ∀ j < width,(realValue (s.memory (marker+j))=0 ↔ prefixMarkers t j=false))
    (hC : ∀ i j,memoryComplex s.memory base width i.val j.val=C i j) :
    ∀ i j,memoryComplex (runFrom maskProgram A tape s ((10*width+8)*width+7)).memory
      base width i.val j.val=qrLowerMask t C i j := by
  intro i j
  rw [mask_steps A tape s b width base marker hpc hs hp hm hbase hmarker,
    maskAfter_prefix_entry s width base marker t hsep hmarkers i j]
  unfold qrLowerMask
  rw [hC i j]

end SchurFormal.QRTriMaskVM
