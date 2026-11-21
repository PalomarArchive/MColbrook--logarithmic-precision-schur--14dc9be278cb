module
public import Schur.LocalSplitLinking
public import Schur.LocalSplitWorkspace
public import Schur.QRSubroutineCall
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

structure SplitData where
  m : ℕ
  input : ℕ
  basis : ℕ
  work : ℕ
  count : ℕ
  width : ℕ
  terms : ℕ
  ell : ℕ
  cap : ℕ
  horizontal : Bool
  cut : ℝ
  R : ℝ

structure SplitCallFrame (s t : MachineState splitProgram) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  bits : t.usedBits=s.usedBits
  naturals : ∀r,128≤r.val→t.naturals r=s.naturals r
  reals : ∀r,64≤r.val→t.reals r=s.reals r

structure SplitInputs (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 128=p.m
  input : s.naturals 129=p.input
  basis : s.naturals 130=p.basis
  work : s.naturals 131=p.work
  used : s.naturals 135=used
  cap : s.naturals 136=p.cap
  count : s.naturals 137=p.count
  width : s.naturals 138=p.width
  terms : s.naturals 139=p.terms
  ell : s.naturals 140=p.ell
  horizontal : s.naturals 143=if p.horizontal then 1 else 0
  cut : realValue (s.reals 128)=p.cut
  threshold : realValue (s.reals 129)=p.R^100/4
  logTwo : realValue (s.reals 130)=samplerReducedLog b p.terms 2
  pi : realValue (s.reals 131)=samplerRoundedPi b p.terms

structure SplitContext (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    extends SplitInputs s b p used : Prop where
  identity : s.naturals 133=0
  flag : s.naturals 134=0
  y : s.naturals 144=yBase p.work p.m
  entries : s.naturals 145=2*p.m*p.m
  inverseR : s.naturals 146=inverseR p.work p.m
  inverseU : s.naturals 147=inverseU p.work p.m
  inverseX : s.naturals 148=inverseX p.work p.m
  inverseScratch : s.naturals 149=inverseScratch p.work p.m
  sample : s.naturals 150=sampleBase p.work p.m
  rangeO : s.naturals 151=rangeO p.work p.m
  rangeA : s.naturals 152=rangeA p.work p.m
  rangeR : s.naturals 153=rangeR p.work p.m
  rangeU : s.naturals 154=rangeU p.work p.m
  rangeScratch : s.naturals 155=rangeScratch p.work p.m
  qTemporary : s.naturals 156=qTemporary p.work p.m
  zero : s.naturals 157=0
  one : s.naturals 158=1
  two : s.naturals 159=2
  four : s.naturals 161=4
  ten : s.naturals 162=10
  sixteen : s.naturals 163=16
  twenty : s.naturals 164=20

structure SplitThresholdContext (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    extends SplitContext s b p used : Prop where
  lower : realValue (s.reals 160)=-(p.R^100/4)

theorem split_inputs_call (s t : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitInputs s b p used) (f : SplitCallFrame s t) : SplitInputs t b p used := by
  constructor
  · exact f.status
  · exact f.precision.trans h.precision
  · exact (f.naturals 128 (by decide)).trans h.order
  · exact (f.naturals 129 (by decide)).trans h.input
  · exact (f.naturals 130 (by decide)).trans h.basis
  · exact (f.naturals 131 (by decide)).trans h.work
  · exact (f.naturals 135 (by decide)).trans h.used
  · exact (f.naturals 136 (by decide)).trans h.cap
  · exact (f.naturals 137 (by decide)).trans h.count
  · exact (f.naturals 138 (by decide)).trans h.width
  · exact (f.naturals 139 (by decide)).trans h.terms
  · exact (f.naturals 140 (by decide)).trans h.ell
  · exact (f.naturals 143 (by decide)).trans h.horizontal
  · exact (congrArg realValue (f.reals 128 (by decide))).trans h.cut
  · exact (congrArg realValue (f.reals 129 (by decide))).trans h.threshold
  · exact (congrArg realValue (f.reals 130 (by decide))).trans h.logTwo
  · exact (congrArg realValue (f.reals 131 (by decide))).trans h.pi

theorem split_context_call (s t : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitContext s b p used) (f : SplitCallFrame s t) : SplitContext t b p used := by
  constructor
  · exact split_inputs_call s t b p used h.toSplitInputs f
  · exact (f.naturals 133 (by decide)).trans h.identity
  · exact (f.naturals 134 (by decide)).trans h.flag
  · exact (f.naturals 144 (by decide)).trans h.y
  · exact (f.naturals 145 (by decide)).trans h.entries
  · exact (f.naturals 146 (by decide)).trans h.inverseR
  · exact (f.naturals 147 (by decide)).trans h.inverseU
  · exact (f.naturals 148 (by decide)).trans h.inverseX
  · exact (f.naturals 149 (by decide)).trans h.inverseScratch
  · exact (f.naturals 150 (by decide)).trans h.sample
  · exact (f.naturals 151 (by decide)).trans h.rangeO
  · exact (f.naturals 152 (by decide)).trans h.rangeA
  · exact (f.naturals 153 (by decide)).trans h.rangeR
  · exact (f.naturals 154 (by decide)).trans h.rangeU
  · exact (f.naturals 155 (by decide)).trans h.rangeScratch
  · exact (f.naturals 156 (by decide)).trans h.qTemporary
  · exact (f.naturals 157 (by decide)).trans h.zero
  · exact (f.naturals 158 (by decide)).trans h.one
  · exact (f.naturals 159 (by decide)).trans h.two
  · exact (f.naturals 161 (by decide)).trans h.four
  · exact (f.naturals 162 (by decide)).trans h.ten
  · exact (f.naturals 163 (by decide)).trans h.sixteen
  · exact (f.naturals 164 (by decide)).trans h.twenty

theorem split_threshold_context_call (s t : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (f : SplitCallFrame s t) : SplitThresholdContext t b p used :=
  ⟨split_context_call s t b p used h.toSplitContext f,
    (congrArg realValue (f.reals 160 (by decide))).trans h.lower⟩

theorem split_call_frame {P : Program} (e : SubroutineEmbedding P splitProgram)
    (hLowR : ∀i,(e.reals i).val<64) (hLowN : ∀i,(e.naturals i).val<128)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (hactive : ∀pc,pc≠ret→e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u := projectState e.toRegisterEmbedding 0 s
      let v := runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision ∧ v.usedBits=u.usedBits) :
    let src := runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps
    let dst := runFrom splitProgram A tape s steps
    SplitCallFrame s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧
      (∀i,dst.naturals (e.naturals i)=src.naturals i) := by
  obtain ⟨pc,status,memory,precision,bits,reals,naturals,realFrame,natFrame⟩ :=
    kernel_subroutine_call e ret base hhalt hactive A tape s steps hpc ⟨hfinish.1,hfinish.2.1⟩
  refine ⟨⟨status,precision.trans hfinish.2.2.1,bits.trans hfinish.2.2.2,?_,?_⟩,pc,memory,naturals⟩
  · intro r hr
    apply natFrame r
    intro i heq
    have hv:=congrArg Fin.val heq
    have hi:=hLowN i
    omega
  · intro r hr
    apply realFrame r
    intro i heq
    have hv:=congrArg Fin.val heq
    have hi:=hLowR i
    omega

#print axioms split_inputs_call
#print axioms split_context_call
#print axioms split_threshold_context_call
#print axioms split_call_frame
end SchurFormal.LocalSplitVM
