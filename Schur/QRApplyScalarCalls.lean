module

public import Schur.QRApplyReverseCalls

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRDotVM SchurFormal.MultiplyVM
open SchurFormal.QRCoefficientVM
open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance applyScalarLinked_reals (fallback : Fin 401 → ShapeCode applyShape) :
    NeZero (linkedProgram applyShape applyConstants fallback applyBlocks).realRegisters :=
  ⟨by change (16 : ℕ)≠0;decide⟩

theorem apply_dot_call (fallback : Fin 401 → ShapeCode applyShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : ApplyState fallback) (b width left right : ℕ)
    (w y : EuclideanSpace ℂ (Fin width))
    (hpc : s.pc=130) (hs : s.status=.running) (hp : s.precision=some b)
    (h0 : s.naturals 0=width) (h3 : s.naturals 3=left) (h4 : s.naturals 4=right)
    (hleft : ∀ i : Fin width,memoryComplex s.memory left width 0 i.val=conj (w i.rev))
    (hright : ∀ i : Fin width,memoryComplex s.memory right width i.val 0=y i.rev) :
    let t := runFrom _ A tape s (24*width+9)
    ApplyCallFrame fallback s t ∧ t.pc=190 ∧ t.memory=s.memory ∧
      (⟨realValue (t.reals 10),realValue (t.reals 11)⟩ : ℂ)=qrRoundedInner b w y := by
  let e := applyDotEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := dot_evaluate_entry A tape u b width left right rfl hs hp h0 h3 h4
  have hf := apply_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    60 0 rfl (fun _ h => h) A tape s (24*width+9) hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.2.1⟩
  have hv := dot_reversed_buffers A tape u b width left right w y rfl hs hp h0 h3 h4 hleft hright
  have hz : (⟨realValue ((runFrom _ A tape s (24*width+9)).reals 10),
      realValue ((runFrom _ A tape s (24*width+9)).reals 11)⟩ : ℂ)=
      (⟨realValue ((runFrom _ A tape u (24*width+9)).reals 10),
      realValue ((runFrom _ A tape u (24*width+9)).reals 11)⟩ : ℂ) := by
    apply Complex.ext
    · exact congrArg realValue (hf.2.2.2.1 10)
    · exact congrArg realValue (hf.2.2.2.1 11)
  exact ⟨hf.1,hf.2.1,hf.2.2.1.trans he.2.2.2.1,hz.trans hv⟩

theorem apply_coefficient_call (fallback : Fin 401 → ShapeCode applyShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : ApplyState fallback) (b : ℕ) (hb : 2≤b)
    (hpc : s.pc=220) (hs : s.status=.running) (hp : s.precision=some b)
    (h10 : fitsPrecision b (s.reals 10)) (h11 : fitsPrecision b (s.reals 11)) :
    let t := runFrom _ A tape s 2
    ApplyCallFrame fallback s t ∧ t.pc=222 ∧ t.memory=s.memory ∧
      (⟨realValue (t.reals 0),realValue (t.reals 1)⟩ : ℂ)=
        2*(⟨realValue (s.reals 10),realValue (s.reals 11)⟩ : ℂ) := by
  let e := applyCoefficientEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := coefficient_entry_steps A tape u b rfl hs hp
  have hfinish :
      (runFrom coefficientProgram A tape u 2).pc=2 ∧
        (runFrom coefficientProgram A tape u 2).status=.running ∧
        (runFrom coefficientProgram A tape u 2).precision=u.precision ∧
        (runFrom coefficientProgram A tape u 2).usedBits=u.usedBits := by
    rw [he]
    exact ⟨rfl,hs,rfl,rfl⟩
  have hf := apply_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    2 0 rfl (fun _ h => h) A tape s 2 hpc hfinish
  have hv : (⟨realValue ((runFrom coefficientProgram A tape u 2).reals 0),
      realValue ((runFrom coefficientProgram A tape u 2).reals 1)⟩ : ℂ)=
        2*(⟨realValue (s.reals 10),realValue (s.reals 11)⟩ : ℂ) := by
    rw [he]
    exact coefficient_actual_value u b hb h10 h11
  have hz : (⟨realValue ((runFrom _ A tape s 2).reals 0),
      realValue ((runFrom _ A tape s 2).reals 1)⟩ : ℂ)=
      (⟨realValue ((runFrom coefficientProgram A tape u 2).reals 0),
      realValue ((runFrom coefficientProgram A tape u 2).reals 1)⟩ : ℂ) := by
    apply Complex.ext
    · exact congrArg realValue (hf.2.2.2.1 0)
    · exact congrArg realValue (hf.2.2.2.1 1)
  have hm : (runFrom _ A tape s 2).memory=s.memory := by
    rw [hf.2.2.1,he]
    rfl
  exact ⟨hf.1,hf.2.1,hm,hz.trans hv⟩

end SchurFormal.QRApplyVM
