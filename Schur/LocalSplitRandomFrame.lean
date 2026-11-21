module
public import Schur.LocalSplitContext
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

structure SplitRegisterFrame (s t : MachineState splitProgram) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  naturals : ∀r,128≤r.val→t.naturals r=s.naturals r
  reals : ∀r,64≤r.val→t.reals r=s.reals r

theorem split_inputs_register_call (s t : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitInputs s b p used) (f : SplitRegisterFrame s t) : SplitInputs t b p used := by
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

theorem split_context_register_call (s t : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitContext s b p used) (f : SplitRegisterFrame s t) : SplitContext t b p used := by
  constructor
  · exact split_inputs_register_call s t b p used h.toSplitInputs f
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

theorem split_threshold_context_register_call (s t : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (f : SplitRegisterFrame s t) : SplitThresholdContext t b p used :=
  ⟨split_context_register_call s t b p used h.toSplitContext f,
    (congrArg realValue (f.reals 160 (by decide))).trans h.lower⟩

theorem split_random_call_frame {P : Program} (e : SubroutineEmbedding P splitProgram)
    (hLowR : ∀i,(e.reals i).val<64) (hLowN : ∀i,(e.naturals i).val<128)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (hactive : ∀pc,pc≠ret→e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u := projectState e.toRegisterEmbedding 0 s
      let v := runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision) :
    let src := runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps
    let dst := runFrom splitProgram A tape s steps
    SplitRegisterFrame s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧ dst.usedBits=src.usedBits ∧
      (∀i,dst.naturals (e.naturals i)=src.naturals i) := by
  obtain ⟨pc,status,memory,precision,bits,reals,naturals,realFrame,natFrame⟩ :=
    kernel_subroutine_call e ret base hhalt hactive A tape s steps hpc ⟨hfinish.1,hfinish.2.1⟩
  refine ⟨⟨status,precision.trans hfinish.2.2,?_,?_⟩,pc,memory,bits,naturals⟩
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

#print axioms split_inputs_register_call
#print axioms split_context_register_call
#print axioms split_threshold_context_register_call
#print axioms split_random_call_frame
end SchurFormal.LocalSplitVM
