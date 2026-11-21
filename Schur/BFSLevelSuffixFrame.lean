module
public import Schur.BFSLevelMatrixCalls
public import Schur.QRSubroutineCall
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

structure SuffixCallFrame (k : LocalSplitKernel) (s t : MachineState (levelProgram k)) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  bits : t.usedBits=s.usedBits
  naturals : ∀r,r.val<32 ∨ 52≤r.val → t.naturals r=s.naturals r
  reals : ∀r,r.val<16 ∨ 28≤r.val → t.reals r=s.reals r

theorem suffix_call_frame {P : Program} (k : LocalSplitKernel)
    (e : SubroutineEmbedding P (levelProgram k))
    (hR : ∀i,16≤(e.reals i).val ∧ (e.reals i).val<28)
    (hN : ∀i,32≤(e.naturals i).val ∧ (e.naturals i).val<52)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (hactive : ∀pc,pc≠ret→e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (levelProgram k)) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u:=projectState e.toRegisterEmbedding 0 s
      let v:=runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision ∧ v.usedBits=u.usedBits) :
    let src:=runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps
    let dst:=runFrom (levelProgram k) A tape s steps
    SuffixCallFrame k s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧
      (∀i,dst.naturals (e.naturals i)=src.naturals i) := by
  obtain ⟨pc,status,memory,precision,bits,_,naturals,realFrame,natFrame⟩:=
    kernel_subroutine_call e ret base hhalt hactive A tape s steps hpc ⟨hfinish.1,hfinish.2.1⟩
  refine ⟨⟨status,precision.trans hfinish.2.2.1,bits.trans hfinish.2.2.2,?_,?_⟩,pc,memory,naturals⟩
  · intro r hr
    apply natFrame r
    intro i he
    have hv:=congrArg Fin.val he
    have hi:=hN i
    rcases hr with hr|hr <;>omega
  · intro r hr
    apply realFrame r
    intro i he
    have hv:=congrArg Fin.val he
    have hi:=hR i
    rcases hr with hr|hr <;>omega

theorem SuffixCallFrame.trans (k : LocalSplitKernel) (s t u : MachineState (levelProgram k))
    (h : SuffixCallFrame k s t) (g : SuffixCallFrame k t u) : SuffixCallFrame k s u :=
  ⟨g.status,g.precision.trans h.precision,g.bits.trans h.bits,
    fun r hr=>(g.naturals r hr).trans (h.naturals r hr),
    fun r hr=>(g.reals r hr).trans (h.reals r hr)⟩

theorem SuffixCallFrame.counters (k : LocalSplitKernel) (s t : MachineState (levelProgram k))
    (h : SuffixCallFrame k s t) : CounterFrame k s t :=
  ⟨h.naturals 58 (Or.inr (by change 52≤(58:ℕ);decide)),
    h.naturals 59 (Or.inr (by change 52≤(59:ℕ);decide))⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
