module

public import Schur.QRApplyLinking

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRReverseVM SchurFormal.QRDotVM
open SchurFormal.QRCoefficientVM SchurFormal.QRAxpyVM SchurFormal.CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance applyLinked_reals (fallback : Fin 401 → ShapeCode applyShape) :
    NeZero (linkedProgram applyShape applyConstants fallback applyBlocks).realRegisters :=
  ⟨by change (16 : ℕ)≠0;decide⟩

abbrev ApplyState (fallback : Fin 401 → ShapeCode applyShape) :=
  MachineState (linkedProgram applyShape applyConstants fallback applyBlocks)

structure ApplyCallFrame (fallback : Fin 401 → ShapeCode applyShape)
    (s t : ApplyState fallback) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  usedBits : t.usedBits=s.usedBits
  reals : ∀ r,14≤r.val → t.reals r=s.reals r
  naturals : ∀ r,32≤r.val → t.naturals r=s.naturals r

theorem apply_call_transfer {P : Program} (fallback : Fin 401 → ShapeCode applyShape)
    (e : SubroutineEmbedding P (linkedProgram applyShape applyConstants fallback applyBlocks))
    (hR : P.realRegisters≤14) (hN : P.extraNaturals+3≤32)
    (hr : ∀ i,(e.reals i).val=i.val) (hn : ∀ i,(e.naturals i).val=i.val)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (ha : ∀ pc,pc≠ret → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : ApplyState fallback) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u := projectState e.toRegisterEmbedding 0 s
      let v := runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision ∧ v.usedBits=u.usedBits) :
    let u := projectState e.toRegisterEmbedding 0 s
    let src := runFrom P A tape u steps
    let dst := runFrom _ A tape s steps
    ApplyCallFrame fallback s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧
      (∀ i,dst.reals (e.reals i)=src.reals i) ∧
      (∀ i,dst.naturals (e.naturals i)=src.naturals i) := by
  have hf := kernel_subroutine_call e ret base hhalt ha A tape s steps hpc ⟨hfinish.1,hfinish.2.1⟩
  dsimp only at hf ⊢
  have hro (r : Fin 16) (h14 : 14≤r.val) : ∀ i,e.reals i≠r := by
    intro i he
    have hv := congrArg Fin.val he
    rw [hr i] at hv
    have hi := i.isLt
    omega
  have hno (r : Fin 48) (h32 : 32≤r.val) : ∀ i,e.naturals i≠r := by
    intro i he
    have hv := congrArg Fin.val he
    rw [hn i] at hv
    have hi := i.isLt
    omega
  exact ⟨⟨hf.2.1,hf.2.2.2.1.trans hfinish.2.2.1,hf.2.2.2.2.1.trans hfinish.2.2.2,
    fun r h14 => hf.2.2.2.2.2.2.2.1 r (hro r h14),
    fun r h32 => hf.2.2.2.2.2.2.2.2 r (hno r h32)⟩,
    hf.1,hf.2.2.1,hf.2.2.2.2.2.1,hf.2.2.2.2.2.2.1⟩

theorem apply_reverseW_call (fallback : Fin 401 → ShapeCode applyShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : ApplyState fallback) (b width source target : ℕ) (hb : 2≤b)
    (hpc : s.pc=20) (hs : s.status=.running) (hp : s.precision=some b)
    (h3 : s.naturals 3=width) (h4 : s.naturals 4=source) (h5 : s.naturals 5=2)
    (h6 : s.naturals 6=target) (h7 : s.naturals 7=2) (h8 : s.naturals 8=1)
    (hstride : 2≤2)
    (hd : ReverseBuffersDisjoint width source (2) target (2))
    (hfit : ∀ j<width,fitsPrecision b (s.memory (source+(2)*j+1))) :
    let t := runFrom _ A tape s (16*width+5)
    ApplyCallFrame fallback s t ∧ t.pc=45 ∧
      (∀ j<width,reverseComplexAt t.memory (target+(2)*j)=
        star (reverseComplexAt s.memory (source+(2)*(width-1-j)))) ∧
      ∀ a,(∀ j<width,a≠target+(2)*j ∧ a≠target+(2)*j+1) →
        t.memory a=s.memory a := by
  let e := applyReverseWEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := reverse_entry_return A tape u b width source (2) target (2) 1
    rfl hs hp h3 h4 h5 h6 h7 h8
  have hf := apply_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    25 0 rfl (fun _ h => h) A tape s (16*width+5) hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2⟩
  have hval (j : ℕ) (hj : j<width) :
      reverseComplexAt (runFrom _ A tape s (16*width+5)).memory (target+(2)*j)=
        star (reverseComplexAt s.memory (source+(2)*(width-1-j))) := by
    rw [hf.2.2.1]
    have hv := reverse_entry_complex A tape u b width source (2) target (2) 1 hb
      rfl hs hp h3 h4 h5 h6 h7 h8 hstride hd hfit j hj
    simpa [reverseCost,u,projectState] using hv
  have hmem (a : ℕ) (ha : ∀ j<width,a≠target+(2)*j ∧ a≠target+(2)*j+1) :
      (runFrom _ A tape s (16*width+5)).memory a=s.memory a := by
    rw [hf.2.2.1]
    exact reverse_entry_memory_frame A tape u b width source (2) target (2) 1
      rfl hs hp h3 h4 h5 h6 h7 h8 a ha
  exact ⟨hf.1,hf.2.1,hval,hmem⟩

theorem apply_reverseY_call (fallback : Fin 401 → ShapeCode applyShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : ApplyState fallback) (b width source target : ℕ) (hb : 2≤b)
    (hpc : s.pc=70) (hs : s.status=.running) (hp : s.precision=some b)
    (h3 : s.naturals 3=width) (h4 : s.naturals 4=source) (h5 : s.naturals 5=2*width)
    (h6 : s.naturals 6=target) (h7 : s.naturals 7=2*width) (h8 : s.naturals 8=0)
    (hstride : 2≤2*width)
    (hd : ReverseBuffersDisjoint width source (2*width) target (2*width))
    (hfit : ∀ j<width,fitsPrecision b (s.memory (source+(2*width)*j+1))) :
    let t := runFrom _ A tape s (15*width+5)
    ApplyCallFrame fallback s t ∧ t.pc=95 ∧
      (∀ j<width,reverseComplexAt t.memory (target+(2*width)*j)=
        reverseComplexAt s.memory (source+(2*width)*(width-1-j))) ∧
      ∀ a,(∀ j<width,a≠target+(2*width)*j ∧ a≠target+(2*width)*j+1) →
        t.memory a=s.memory a := by
  let e := applyReverseYEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := reverse_entry_return A tape u b width source (2*width) target (2*width) 0
    rfl hs hp h3 h4 h5 h6 h7 h8
  have hf := apply_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    25 0 rfl (fun _ h => h) A tape s (15*width+5) hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2⟩
  have hval (j : ℕ) (hj : j<width) :
      reverseComplexAt (runFrom _ A tape s (15*width+5)).memory (target+(2*width)*j)=
        reverseComplexAt s.memory (source+(2*width)*(width-1-j)) := by
    rw [hf.2.2.1]
    have hv := reverse_entry_complex A tape u b width source (2*width) target (2*width) 0 hb
      rfl hs hp h3 h4 h5 h6 h7 h8 hstride hd hfit j hj
    simpa [reverseCost,u,projectState] using hv
  have hmem (a : ℕ) (ha : ∀ j<width,a≠target+(2*width)*j ∧ a≠target+(2*width)*j+1) :
      (runFrom _ A tape s (15*width+5)).memory a=s.memory a := by
    rw [hf.2.2.1]
    exact reverse_entry_memory_frame A tape u b width source (2*width) target (2*width) 0
      rfl hs hp h3 h4 h5 h6 h7 h8 a ha
  exact ⟨hf.1,hf.2.1,hval,hmem⟩

end SchurFormal.QRApplyVM
