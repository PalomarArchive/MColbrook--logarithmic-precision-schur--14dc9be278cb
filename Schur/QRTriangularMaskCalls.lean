module
public import Schur.QRTriangularMaskLinking

public section
namespace SchurFormal.QRTriMaskVM
open SchurFormal.Operational SchurFormal.FillVM SchurFormal.MaskVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance triMaskCallsLinked_reals (fallback : Fin 151 → ShapeCode triMaskShape) :
    NeZero (linkedProgram triMaskShape triMaskConstants fallback triMaskBlocks).realRegisters :=
  ⟨by change (8 : ℕ)≠0;decide⟩

abbrev TriMaskState (fallback : Fin 151 → ShapeCode triMaskShape) :=
  MachineState (linkedProgram triMaskShape triMaskConstants fallback triMaskBlocks)

structure TriMaskCallFrame (fallback : Fin 151 → ShapeCode triMaskShape)
    (s t : TriMaskState fallback) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  usedBits : t.usedBits=s.usedBits
  reals : ∀ r,2≤r.val → t.reals r=s.reals r
  naturals : ∀ r,12≤r.val → t.naturals r=s.naturals r

theorem triMask_call_transfer {P : Program} (fallback : Fin 151 → ShapeCode triMaskShape)
    (e : SubroutineEmbedding P (linkedProgram triMaskShape triMaskConstants fallback triMaskBlocks))
    (hR : P.realRegisters≤2) (hN : P.extraNaturals+3≤12)
    (hr : ∀ i,(e.reals i).val=i.val) (hn : ∀ i,(e.naturals i).val=i.val)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (ha : ∀ pc,pc≠ret → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : TriMaskState fallback) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u := projectState e.toRegisterEmbedding 0 s
      let v := runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision ∧ v.usedBits=u.usedBits) :
    let u := projectState e.toRegisterEmbedding 0 s
    let src := runFrom P A tape u steps
    let dst := runFrom _ A tape s steps
    TriMaskCallFrame fallback s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧
      (∀ i,dst.reals (e.reals i)=src.reals i) ∧
      (∀ i,dst.naturals (e.naturals i)=src.naturals i) := by
  have hf := kernel_subroutine_call e ret base hhalt ha A tape s steps hpc
    ⟨hfinish.1,hfinish.2.1⟩
  dsimp only at hf ⊢
  have hro (r : Fin 8) (h2 : 2≤r.val) : ∀ i,e.reals i≠r := by
    intro i he
    have hv := congrArg Fin.val he
    rw [hr i] at hv
    have hi := i.isLt
    omega
  have hno (r : Fin 32) (h12 : 12≤r.val) : ∀ i,e.naturals i≠r := by
    intro i he
    have hv := congrArg Fin.val he
    rw [hn i] at hv
    have hi := i.isLt
    omega
  exact ⟨⟨hf.2.1,hf.2.2.2.1.trans hfinish.2.2.1,
    hf.2.2.2.2.1.trans hfinish.2.2.2,
    fun r h2 => hf.2.2.2.2.2.2.2.1 r (hro r h2),
    fun r h12 => hf.2.2.2.2.2.2.2.2 r (hno r h12)⟩,
    hf.1,hf.2.2.1,hf.2.2.2.2.2.1,hf.2.2.2.2.2.2.1⟩


theorem triMask_fill_call (fallback : Fin 151 → ShapeCode triMaskShape)
    (e : SubroutineEmbedding fillProgram (linkedProgram triMaskShape triMaskConstants fallback triMaskBlocks))
    (hr : ∀ i,(e.reals i).val=i.val) (hn : ∀ i,(e.naturals i).val=i.val)
    (ha : ∀ pc,pc≠10 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : TriMaskState fallback) (count base : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running)
    (h3 : s.naturals 3=count) (h4 : s.naturals 4=base) :
    let t := runFrom _ A tape s (4*count+3)
    TriMaskCallFrame fallback s t ∧ t.pc=e.labels 10 ∧
      ∀ a,t.memory a=if base≤a ∧ a<base+count then s.reals 0 else s.memory a := by
  let u := projectState e.toRegisterEmbedding 0 s
  have un (i : Fin 8) : u.naturals i=s.naturals ⟨i.val,by change i.val<32;have hi := i.isLt;omega⟩ := by
    change s.naturals (e.naturals i)=_
    congr 1
    exact Fin.ext (hn i)
  have ur : u.reals 0=s.reals 0 := by
    change s.reals (e.reals 0)=_
    congr 1
    exact Fin.ext (hr 0)
  have u3 : u.naturals 3=count := (un 3).trans h3
  have u4 : u.naturals 4=base := (un 4).trans h4
  have he := fill_steps A tape u count base rfl hs u3 u4
  have hm := fillAfter_frame u count base
  have hf := triMask_call_transfer fallback e (by decide) (by decide) hr hn
    10 4 rfl ha A tape s (4*count+3) hpc
    (by dsimp only;rw [he];exact ⟨hm.1,hm.2.2.2.trans hs,hm.2.1,hm.2.2.1⟩)
  exact ⟨hf.1,hf.2.1,fun a => by
    rw [hf.2.2.1,fill_program_memory A tape u count base rfl hs u3 u4 a,ur]
    rfl⟩

theorem triMask_core_call (fallback : Fin 151 → ShapeCode triMaskShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : TriMaskState fallback) (b width base marker t : ℕ)
    (C : Matrix (Fin width) (Fin width) ℂ)
    (hpc : s.pc=80) (hs : s.status=.running) (hp : s.precision=some b)
    (h0 : s.naturals 0=width) (h3 : s.naturals 3=base) (h4 : s.naturals 4=marker)
    (hsep : marker+width≤base ∨ base+2*width*width≤marker)
    (hmarkers : ∀ j<width,(realValue (s.memory (marker+j))=0 ↔ prefixMarkers t j=false))
    (hC : ∀ i j,SchurFormal.MultiplyVM.memoryComplex s.memory base width i.val j.val=C i j) :
    let q := runFrom _ A tape s ((10*width+8)*width+7)
    TriMaskCallFrame fallback s q ∧ q.pc=130 ∧
      (∀ i j,SchurFormal.MultiplyVM.memoryComplex q.memory base width i.val j.val=qrLowerMask t C i j) ∧
      ∀ a,(a<base ∨ base+2*width*width≤a) → q.memory a=s.memory a := by
  let e := triMaskCoreEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := mask_steps A tape u b width base marker rfl hs hp h0 h3 h4
  have hm := maskAfter_frame u width base marker
  have hf := triMask_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    50 3 rfl (fun _ h => h) A tape s ((10*width+8)*width+7) hpc
    (by dsimp only;rw [he];exact ⟨hm.1,hm.2.2.2.trans hs,hm.2.1,hm.2.2.1⟩)
  have hv := mask_program_prefix A tape u b base marker t C rfl hs hp h0 h3 h4 hsep hmarkers hC
  have hmem (a : ℕ) (ha : a<base ∨ base+2*width*width≤a) :
      (runFrom _ A tape s ((10*width+8)*width+7)).memory a=s.memory a := by
    rw [hf.2.2.1,he]
    exact rowsAfter_memory_outside (setupAfter u) width base marker 0 0 width a (by omega) ha
  exact ⟨hf.1,hf.2.1,fun i j => by rw [hf.2.2.1];exact hv i j,hmem⟩

end SchurFormal.QRTriMaskVM
