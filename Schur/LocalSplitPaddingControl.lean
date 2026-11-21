module
public import Schur.LocalSplitContext
public import Schur.LocalSplitControl
public import Schur.FillProgram
public import Schur.CopyProgram
public import Schur.LocalSplitPaddingCall
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

@[simp] theorem split_round_zero_value (b : ℕ) : realValue (roundBits b 0)=0 := by
  simp [roundBits,realValue,floatZero]

theorem pad_zero_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b count base : ℕ)
    (hpc : s.pc=3700) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=count) (hb : s.naturals 4=base) :
    let result:=runFrom splitProgram A tape s (4*count+3)
    SplitCallFrame s result ∧ result.pc=3710 ∧
      ∀a,result.memory a=if base≤a ∧ a<base+count then s.reals 0 else s.memory a := by
  let src:=projectState fillOEmbedding.toRegisterEmbedding 0 s
  have execution:=FillVM.fill_steps A tape src count base rfl hs hc hb
  have metadata:=FillVM.fillAfter_frame src count base
  have frame:=split_call_frame fillOEmbedding
    (by intro i;rw [fillO_embedding_reals];exact lt_of_lt_of_le i.isLt (by decide))
    (by intro i;rw [fillO_embedding_naturals];exact lt_of_lt_of_le i.isLt (by decide))
    10 4 rfl (fun _ h=>h) A tape s (4*count+3) hpc
    (by dsimp only;rw [execution];exact ⟨metadata.1,metadata.2.2.2.trans hs,metadata.2.1,metadata.2.2.1⟩)
  refine ⟨frame.1,frame.2.1,?_⟩
  intro a
  rw [frame.2.2.1,FillVM.fill_program_memory A tape src count base rfl hs hc hb a]
  rfl

theorem split_sample_commit {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=3649) (h : SplitThresholdContext s b p used) (next : ℕ) (hflag : s.naturals 15=0) (hnext : s.naturals 8=next) :
    let t := runFrom splitProgram A tape s 6
    SplitThresholdContext t b p next ∧ t.pc=3700 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 3=2*p.m*p.m ∧ t.naturals 4=rangeO p.work p.m ∧ realValue (t.reals 0)=0 := by
  let t := runFrom splitProgram A tape s 6
  have ci : SplitInputs t b p next := by
    constructor <;>simp [t,runFrom,transition,hpc,sampler_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hflag,hnext]
  have cc : SplitContext t b p next := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,sampler_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hflag,hnext]
  have ct : SplitThresholdContext t b p next := ⟨cc,by simp [t,runFrom,transition,hpc,sampler_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hflag,hnext]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,sampler_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hflag,hnext]

theorem split_padding_prepare {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=3710) (h : SplitThresholdContext s b p used) (r : ℕ) (hr : s.naturals 132=r) :
    let t := runFrom splitProgram A tape s 12
    SplitThresholdContext t b p used ∧ t.pc=3720 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      CopyVM.Inputs (projectState copyOEmbedding.toRegisterEmbedding 0 t) (paddingConfig p.m r (sampleBase p.work p.m) (rangeO p.work p.m)) := by
  let t := runFrom splitProgram A tape s 12
  have ci : SplitInputs t b p used := by
    constructor <;>simp [t,runFrom,transition,hpc,fillO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hr]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,fillO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hr]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,fillO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hr]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  · simp [t,runFrom,transition,hpc,fillO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hr]
  · simp [t,runFrom,transition,hpc,fillO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hr]
  · simp [t,runFrom,transition,hpc,fillO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hr]
  · have cmap (i : Fin 20) : copyOEmbedding.naturals i = (⟨i.val,lt_trans i.isLt (by decide)⟩ : Fin 192) := Fin.ext (copyO_embedding_naturals i)
    constructor <;>simp [t,runFrom,transition,hpc,fillO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase,splitConstants,split_round_zero_value,hr,projectState,cmap,paddingConfig]


theorem split_sample_reject {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=3649) (h : SplitThresholdContext s b p used) (hflag : s.naturals 15≠0) :
    let t := runFrom splitProgram A tape s 3
    t.pc=5999 ∧ t.status=.running ∧ t.precision=some b ∧ t.usedBits=s.usedBits ∧
      t.memory=s.memory ∧ t.naturals 134=1 ∧ t.naturals 135=used := by
  simp [runFrom,transition,hpc,h.status,h.precision,h.zero,h.used,hflag,sampler_return]

#print axioms pad_zero_call
#print axioms split_sample_commit
#print axioms split_padding_prepare
#print axioms split_sample_reject
end SchurFormal.LocalSplitVM
