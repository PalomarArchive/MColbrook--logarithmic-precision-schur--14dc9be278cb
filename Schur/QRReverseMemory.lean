module

public import Schur.QRReverseExecution

public section
namespace SchurFormal.QRReverseVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def ReverseBuffersDisjoint (width src srcStride dst dstStride : ℕ) : Prop :=
  ∀ i < width, ∀ j < width, ∀ c < 2, ∀ d < 2,
    src+srcStride*i+c ≠ dst+dstStride*j+d

theorem strided_component_injective (base stride i j c d : ℕ)
    (hs : 2 ≤ stride) (hc : c < 2) (hd : d < 2)
    (he : base+stride*i+c = base+stride*j+d) : i=j ∧ c=d := by
  have hij : i=j := by
    rcases lt_trichotomy i j with hl | heq | hg
    · have hgap : stride*i+stride ≤ stride*j := by
        simpa only [Nat.mul_add,Nat.mul_one] using
          Nat.mul_le_mul_left stride (show i+1 ≤ j by omega)
      omega
    · exact heq
    · have hgap : stride*j+stride ≤ stride*i := by
        simpa only [Nat.mul_add,Nat.mul_one] using
          Nat.mul_le_mul_left stride (show j+1 ≤ i by omega)
      omega
  subst j
  exact ⟨rfl,by omega⟩

theorem reverse_after_memory_frame (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode k a : ℕ)
    (ha : ∀ j < k, a ≠ dst+dstStride*j ∧ a ≠ dst+dstStride*j+1) :
    (reverseAfter b width src srcStride dst dstStride mode 0 s k).memory a = s.memory a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ha k (by omega)
    have hprev := ih (fun j hj => ha j (by omega))
    simpa [reverseAfter,reverseIteration,hk.1,hk.2] using hprev

theorem reverse_after_source (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode k i c : ℕ)
    (hk : k ≤ width) (hi : i < width) (hc : c < 2)
    (hd : ReverseBuffersDisjoint width src srcStride dst dstStride) :
    (reverseAfter b width src srcStride dst dstStride mode 0 s k).memory
      (src+srcStride*i+c) = s.memory (src+srcStride*i+c) := by
  apply reverse_after_memory_frame
  intro j hj
  exact ⟨by simpa using hd i hi j (by omega) c hc 0 (by omega),
    hd i hi j (by omega) c hc 1 (by omega)⟩

theorem reverse_after_destination (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode k : ℕ)
    (hk : k ≤ width) (hstride : 2 ≤ dstStride)
    (hd : ReverseBuffersDisjoint width src srcStride dst dstStride) :
    ∀ j < k,
      (reverseAfter b width src srcStride dst dstStride mode 0 s k).memory
        (dst+dstStride*j) = s.memory (src+srcStride*(width-1-j)) ∧
      (reverseAfter b width src srcStride dst dstStride mode 0 s k).memory
        (dst+dstStride*j+1) =
        reverseImag b mode (s.memory (src+srcStride*(width-1-j)+1)) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    have hr : width-1-k < width := by omega
    have hs0 := reverse_after_source s b width src srcStride dst dstStride mode k
      (width-1-k) 0 (by omega) hr (by omega) hd
    have hs1 := reverse_after_source s b width src srcStride dst dstStride mode k
      (width-1-k) 1 (by omega) hr (by omega) hd
    by_cases hjk : j=k
    · subst j
      constructor
      · simpa [reverseAfter,reverseIteration] using hs0
      · simpa [reverseAfter,reverseIteration] using congrArg (reverseImag b mode) hs1
    · have hjprev : j<k := by omega
      have hp := ih (by omega) j hjprev
      have h00 : dst+dstStride*j ≠ dst+dstStride*k := by
        intro he
        have ht := strided_component_injective dst dstStride j k 0 0
          hstride (by omega) (by omega) (by simpa using he)
        exact hjk ht.1
      have h01 : dst+dstStride*j ≠ dst+dstStride*k+1 := by
        intro he
        have ht := strided_component_injective dst dstStride j k 0 1
          hstride (by omega) (by omega) (by simpa using he)
        omega
      have h10 : dst+dstStride*j+1 ≠ dst+dstStride*k := by
        intro he
        have ht := strided_component_injective dst dstStride j k 1 0
          hstride (by omega) (by omega) (by simpa using he)
        omega
      have h11 : dst+dstStride*j+1 ≠ dst+dstStride*k+1 := by
        intro he
        have ht := strided_component_injective dst dstStride j k 1 1
          hstride (by omega) (by omega) he
        exact hjk ht.1
      have hdsne : dstStride ≠ 0 := by omega
      constructor
      · simpa [hjk,hdsne,reverseAfter,reverseIteration,Function.update_apply,h00,h01,Ne.symm h00,Ne.symm h01] using hp.1
      · simpa [hjk,hdsne,reverseAfter,reverseIteration,Function.update_apply,h10,h11,Ne.symm h10,Ne.symm h11] using hp.2

theorem reverseImag_value (b mode : ℕ) (hb : 2 ≤ b) (x : BinaryFloat)
    (hx : fitsPrecision b x) :
    realValue (reverseImag b mode x) = if mode=0 then realValue x else -realValue x := by
  by_cases hm : mode=0
  · simp [reverseImag,hm]
  · simpa [reverseImag,hm] using roundBits_neg_stored b hb x hx



theorem reverse_entry_destination {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src)
    (hss : s.naturals 5=srcStride) (hdst : s.naturals 6=dst)
    (hds : s.naturals 7=dstStride) (hm : s.naturals 8=mode)
    (hstride : 2 ≤ dstStride)
    (hd : ReverseBuffersDisjoint width src srcStride dst dstStride)
    (j : ℕ) (hj : j<width) :
    let t := runFrom reverseProgram A tape s (reverseCost mode*width+5)
    t.memory (dst+dstStride*j) = s.memory (src+srcStride*(width-1-j)) ∧
      t.memory (dst+dstStride*j+1) =
        reverseImag b mode (s.memory (src+srcStride*(width-1-j)+1)) := by
  rw [reverse_entry_steps A tape s b width src srcStride dst dstStride mode
    hpc hs hp hw hsrc hss hdst hds hm]
  exact reverse_after_destination (reverseInitialize s b)
    b width src srcStride dst dstStride mode width le_rfl hstride hd j hj

theorem reverse_entry_memory_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src)
    (hss : s.naturals 5=srcStride) (hdst : s.naturals 6=dst)
    (hds : s.naturals 7=dstStride) (hm : s.naturals 8=mode)
    (a : ℕ) (ha : ∀ j<width,a≠dst+dstStride*j ∧ a≠dst+dstStride*j+1) :
    (runFrom reverseProgram A tape s (reverseCost mode*width+5)).memory a=s.memory a := by
  rw [reverse_entry_steps A tape s b width src srcStride dst dstStride mode
    hpc hs hp hw hsrc hss hdst hds hm]
  exact reverse_after_memory_frame (reverseInitialize s b)
    b width src srcStride dst dstStride mode width a ha

@[expose] noncomputable def reverseComplexAt (memory : ℕ → BinaryFloat) (a : ℕ) : ℂ :=
  ⟨realValue (memory a),realValue (memory (a+1))⟩

theorem reverse_entry_complex {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode : ℕ)
    (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src)
    (hss : s.naturals 5=srcStride) (hdst : s.naturals 6=dst)
    (hds : s.naturals 7=dstStride) (hm : s.naturals 8=mode)
    (hstride : 2≤dstStride)
    (hd : ReverseBuffersDisjoint width src srcStride dst dstStride)
    (hfit : ∀ j<width,fitsPrecision b (s.memory (src+srcStride*j+1)))
    (j : ℕ) (hj : j<width) :
    reverseComplexAt
      (runFrom reverseProgram A tape s (reverseCost mode*width+5)).memory
      (dst+dstStride*j) =
    if mode=0 then reverseComplexAt s.memory (src+srcStride*(width-1-j))
      else star (reverseComplexAt s.memory (src+srcStride*(width-1-j))) := by
  have hret := reverse_entry_destination A tape s b width src srcStride dst dstStride mode
    hpc hs hp hw hsrc hss hdst hds hm hstride hd j hj
  have hr : width-1-j<width := by omega
  have hv := reverseImag_value b mode hb (s.memory (src+srcStride*(width-1-j)+1))
    (hfit (width-1-j) hr)
  apply Complex.ext
  · change realValue ((runFrom reverseProgram A tape s
      (reverseCost mode*width+5)).memory (dst+dstStride*j)) = _
    rw [hret.1]
    by_cases hmode : mode=0 <;> simp [reverseComplexAt,hmode]
  · change realValue ((runFrom reverseProgram A tape s
      (reverseCost mode*width+5)).memory (dst+dstStride*j+1)) = _
    rw [hret.2,hv]
    by_cases hmode : mode=0 <;> simp [reverseComplexAt,hmode]


end SchurFormal.QRReverseVM
