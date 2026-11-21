module

public import Schur.QRUnitLinking
public import Schur.QRVectorRefinement

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational SchurFormal.QRNormVM SchurFormal.QRPhaseVM
open SchurFormal.QRLeadingVM SchurFormal.QRAxpyVM SchurFormal.QRNormalizeVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance unitLinked_reals (fallback : Fin 251 → ShapeCode unitShape) :
    NeZero (linkedProgram unitShape unitConstants fallback unitBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩
local instance unitLinked_literals (fallback : Fin 251 → ShapeCode unitShape) :
    NeZero (linkedProgram unitShape unitConstants fallback unitBlocks).literals :=
  ⟨by change (2 : ℕ)≠0;decide⟩

abbrev UnitState (fallback : Fin 251 → ShapeCode unitShape) :=
  MachineState (linkedProgram unitShape unitConstants fallback unitBlocks)

structure UnitCallFrame (fallback : Fin 251 → ShapeCode unitShape)
    (s t : UnitState fallback) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  usedBits : t.usedBits=s.usedBits
  reals : ∀ r,14≤r.val → t.reals r=s.reals r
  naturals : ∀ r,16≤r.val → t.naturals r=s.naturals r

theorem unit_call_transfer {P : Program} (fallback : Fin 251 → ShapeCode unitShape)
    (e : SubroutineEmbedding P (linkedProgram unitShape unitConstants fallback unitBlocks))
    (hR : P.realRegisters≤14) (hN : P.extraNaturals+3≤16)
    (hr : ∀ i,(e.reals i).val=i.val) (hn : ∀ i,(e.naturals i).val=i.val)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (ha : ∀ pc,pc≠ret → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : UnitState fallback) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u := projectState e.toRegisterEmbedding 0 s
      let v := runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision ∧ v.usedBits=u.usedBits) :
    let u := projectState e.toRegisterEmbedding 0 s
    let src := runFrom P A tape u steps
    let dst := runFrom _ A tape s steps
    UnitCallFrame fallback s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧
      (∀ i,dst.reals (e.reals i)=src.reals i) ∧
      (∀ i,dst.naturals (e.naturals i)=src.naturals i) := by
  have hf := kernel_subroutine_call e ret base hhalt ha A tape s steps hpc
    ⟨hfinish.1,hfinish.2.1⟩
  dsimp only at hf ⊢
  have hro (r : Fin 32) (h14 : 14≤r.val) : ∀ i,e.reals i≠r := by
    intro i he
    have hv := congrArg Fin.val he
    rw [hr i] at hv
    have hi := i.isLt
    omega
  have hno (r : Fin 32) (h16 : 16≤r.val) : ∀ i,e.naturals i≠r := by
    intro i he
    have hv := congrArg Fin.val he
    rw [hn i] at hv
    have hi := i.isLt
    omega
  exact ⟨⟨hf.2.1,hf.2.2.2.1.trans hfinish.2.2.1,
    hf.2.2.2.2.1.trans hfinish.2.2.2,
    fun r h14 => hf.2.2.2.2.2.2.2.1 r (hro r h14),
    fun r h16 => hf.2.2.2.2.2.2.2.2 r (hno r h16)⟩,
    hf.1,hf.2.2.1,hf.2.2.2.2.2.1,hf.2.2.2.2.2.2.1⟩

theorem unit_normX_call (fallback : Fin 251 → ShapeCode unitShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : UnitState fallback) (b width base : ℕ) (hb : 2≤b)
    (hpc : s.pc=20) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (ha : s.naturals 4=base) :
    let t := runFrom _ A tape s (11*width+6)
    UnitCallFrame fallback s t ∧ t.pc=36 ∧ t.memory=s.memory ∧
      realValue (t.reals 6)=qrRoundedNorm b ((List.range width).map (normMemoryVector s.memory base)) := by
  let e := unitNormXEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := norm_evaluate_entry A tape u b width base hb rfl hs hp hw ha
  have hf := unit_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    16 0 rfl (fun _ h => h) A tape s (11*width+6) hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.2.1⟩
  exact ⟨hf.1,hf.2.1,hf.2.2.1.trans he.2.2.2.1,
    (congrArg realValue (hf.2.2.2.1 6)).trans he.2.2.2.2.2⟩

theorem unit_normV_call (fallback : Fin 251 → ShapeCode unitShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : UnitState fallback) (b width base : ℕ) (hb : 2≤b)
    (hpc : s.pc=160) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (ha : s.naturals 4=base) :
    let t := runFrom _ A tape s (11*width+6)
    UnitCallFrame fallback s t ∧ t.pc=176 ∧ t.memory=s.memory ∧
      realValue (t.reals 6)=qrRoundedNorm b ((List.range width).map (normMemoryVector s.memory base)) := by
  let e := unitNormVEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := norm_evaluate_entry A tape u b width base hb rfl hs hp hw ha
  have hf := unit_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    16 0 rfl (fun _ h => h) A tape s (11*width+6) hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.2.1⟩
  exact ⟨hf.1,hf.2.1,hf.2.2.1.trans he.2.2.2.1,
    (congrArg realValue (hf.2.2.2.1 6)).trans he.2.2.2.2.2⟩

theorem unit_phase_call (fallback : Fin 251 → ShapeCode unitShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : UnitState fallback) (b : ℕ) (hb : 2≤b)
    (hpc : s.pc=50) (hs : s.status=.running) (hp : s.precision=some b) :
    let t := runFrom _ A tape s 9
    UnitCallFrame fallback s t ∧ t.pc=61 ∧ t.memory=s.memory ∧
      (⟨realValue (t.reals 8),realValue (t.reals 9)⟩ : ℂ)=
        qrRoundedPhase b (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ) := by
  let e := unitPhaseEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := phase_entry_return A tape u b hb rfl hs hp
  have hf := unit_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    11 0 rfl (fun _ h => h) A tape s 9 hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.2.1⟩
  have hv : (⟨realValue ((runFrom _ A tape s 9).reals 8),
      realValue ((runFrom _ A tape s 9).reals 9)⟩ : ℂ)=
      (⟨realValue ((runFrom _ A tape u 9).reals 8),
      realValue ((runFrom _ A tape u 9).reals 9)⟩ : ℂ) := by
    apply Complex.ext
    · exact congrArg realValue (hf.2.2.2.1 8)
    · exact congrArg realValue (hf.2.2.2.1 9)
  exact ⟨hf.1,hf.2.1,hf.2.2.1.trans he.2.2.2.1,hv.trans he.2.2.2.2.2⟩



theorem unit_leading_call (fallback : Fin 251 → ShapeCode unitShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : UnitState fallback) (b : ℕ)
    (hpc : s.pc=140) (hs : s.status=.running) (hp : s.precision=some b)
    (hphase : (⟨realValue (s.reals 2),realValue (s.reals 3)⟩ : ℂ)=
      qrRoundedPhase b (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)) :
    let t := runFrom _ A tape s 4
    UnitCallFrame fallback s t ∧ t.pc=144 ∧ t.memory=s.memory ∧
      (⟨realValue (t.reals 7),realValue (t.reals 8)⟩ : ℂ)=
        qrRoundedLeadingUpdate b (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)
          (realValue (s.reals 4)) := by
  let e := unitLeadingEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := leading_entry_return A tape u b rfl hs hp hphase
  have hf := unit_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    4 0 rfl (fun _ h => h) A tape s 4 hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.2.1⟩
  have hv : (⟨realValue ((runFrom _ A tape s 4).reals 7),
      realValue ((runFrom _ A tape s 4).reals 8)⟩ : ℂ)=
      (⟨realValue ((runFrom _ A tape u 4).reals 7),
      realValue ((runFrom _ A tape u 4).reals 8)⟩ : ℂ) := by
    apply Complex.ext
    · exact congrArg realValue (hf.2.2.2.1 7)
    · exact congrArg realValue (hf.2.2.2.1 8)
  exact ⟨hf.1,hf.2.1,hf.2.2.1.trans he.2.2.2.1,hv.trans he.2.2.2.2.2⟩

theorem unit_copy_call (fallback : Fin 251 → ShapeCode unitShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : UnitState fallback) (b width src dst : ℕ) (hb : 2≤b)
    (hpc : s.pc=80) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (h4 : s.naturals 4=src) (h5 : s.naturals 5=2)
    (h6 : s.naturals 6=src) (h7 : s.naturals 7=2)
    (h8 : s.naturals 8=dst) (h9 : s.naturals 9=2)
    (h0r : realValue (s.reals 0)=0) (h1r : realValue (s.reals 1)=0)
    (hd : QRReverseVM.ReverseBuffersDisjoint width src 2 dst 2)
    (hfit : ∀ j<width,fitsPrecision b (s.memory (src+2*j)) ∧
      fitsPrecision b (s.memory (src+2*j+1))) :
    let t := runFrom _ A tape s (25*width+4)
    UnitCallFrame fallback s t ∧ t.pc=120 ∧
      axpyBufferVector width t.memory dst 2=axpyBufferVector width s.memory src 2 ∧
      ∀ a,(∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) → t.memory a=s.memory a := by
  let e := unitCopyEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := axpy_entry_return A tape u b width src 2 src 2 dst 2
    rfl hs hp hw h4 h5 h6 h7 h8 h9
  have hf := unit_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    40 0 rfl (fun _ h => h) A tape s (25*width+4) hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.1⟩
  have hv := axpy_entry_copy A tape u b width src 2 src 2 dst 2 hb
    rfl hs hp hw h4 h5 h6 h7 h8 h9 (by decide) hd hd h0r h1r hfit
  have hval : axpyBufferVector width (runFrom _ A tape s (25*width+4)).memory dst 2=
      axpyBufferVector width s.memory src 2 := by
    rw [hf.2.2.1]
    exact hv
  have hmem (a : ℕ) (ha : ∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) :
      (runFrom _ A tape s (25*width+4)).memory a=s.memory a := by
    rw [hf.2.2.1]
    exact axpy_entry_memory_frame A tape u b width src 2 src 2 dst 2
      rfl hs hp hw h4 h5 h6 h7 h8 h9 a ha
  exact ⟨hf.1,hf.2.1,hval,hmem⟩

theorem unit_normalize_success_call (fallback : Fin 251 → ShapeCode unitShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : UnitState fallback) (b width base : ℕ)
    (hpc : s.pc=190) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (h4 : s.naturals 4=base) (h5 : s.naturals 5=base)
    (hd : realValue (s.reals 2)≠0)
    (hnorm : realValue (s.reals 2)=qrRoundedNorm b
      (List.ofFn (WithLp.ofLp (normalizeBufferVector width s.memory base)))) :
    let t := runFrom _ A tape s (14*width+7)
    UnitCallFrame fallback s t ∧ t.pc=213 ∧ t.naturals 9=0 ∧
      normalizeBufferVector width t.memory base=
        qrRoundedNormalize b (normalizeBufferVector width s.memory base) ∧
      ∀ a,(∀ j<width,a≠base+2*j ∧ a≠base+2*j+1) → t.memory a=s.memory a := by
  let e := unitNormalizeEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := normalize_entry_success_return A tape u b width base base rfl hs hp hw h4 h5 hd
  have hf := unit_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    23 0 rfl (fun _ h => h) A tape s (14*width+7) hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.1⟩
  have hval : normalizeBufferVector width (runFrom _ A tape s (14*width+7)).memory base=
      qrRoundedNormalize b (normalizeBufferVector width s.memory base) := by
    rw [hf.2.2.1]
    exact normalize_entry_vector A tape u b width base rfl hs hp hw h4 h5 hd hnorm
  have hflag : (runFrom _ A tape s (14*width+7)).naturals 9=0 :=
    (hf.2.2.2.2 9).trans he.2.2.2.2.2
  have hmem (a : ℕ) (ha : ∀ j<width,a≠base+2*j ∧ a≠base+2*j+1) :
      (runFrom _ A tape s (14*width+7)).memory a=s.memory a := by
    rw [hf.2.2.1]
    exact normalize_entry_memory_frame A tape u b width base base rfl hs hp hw h4 h5 hd a ha
  exact ⟨hf.1,hf.2.1,hflag,hval,hmem⟩

theorem unit_normalize_reject_call (fallback : Fin 251 → ShapeCode unitShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : UnitState fallback) (b : ℕ)
    (hpc : s.pc=190) (hs : s.status=.running) (hp : s.precision=some b)
    (hd : realValue (s.reals 2)=0) :
    let t := runFrom _ A tape s 7
    UnitCallFrame fallback s t ∧ t.pc=213 ∧ t.memory=s.memory ∧ t.naturals 9=1 := by
  let e := unitNormalizeEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := normalize_entry_reject_return A tape u b rfl hs hp hd
  have hf := unit_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    23 0 rfl (fun _ h => h) A tape s 7 hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.1⟩
  exact ⟨hf.1,hf.2.1,hf.2.2.1.trans he.2.2.2.2.1,
    (hf.2.2.2.2 9).trans he.2.2.2.2.2.1⟩


end SchurFormal.QRUnitVM
