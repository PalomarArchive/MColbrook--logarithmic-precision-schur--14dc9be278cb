module
public import Schur.BFSLevelSuffixLayout
public import Schur.BFSLevelSuffixControl
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

structure SuffixOutside (p : SuffixData) (addr : ℕ) : Prop where
  basis : addr<p.newBasis ∨ p.newBasis+2*p.n*p.n ≤ addr
  adjoint : addr<p.adjoint ∨ p.adjoint+2*p.n*p.n ≤ addr
  left : addr<p.left ∨ p.left+2*p.n*p.n ≤ addr
  raw : addr<p.raw ∨ p.raw+2*p.n*p.n ≤ addr
  scratch : addr ≠ p.scratch

@[expose] def SuffixStableNative (i : ℕ) : Prop :=
  (i<32 ∨ 52 ≤ i) ∧ i ≠ 9 ∧ i ≠ 23 ∧ i ≠ 53 ∧ i ≠ 54 ∧ i ≠ 55 ∧ i ≠ 57

structure SuffixTotalReturn (k : LocalSplitKernel)
    (initial current : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData) : Prop where
  pc : current.pc=controlLabel k 1199 (by decide)
  status : current.status=.running
  precision : current.precision=some b
  bits : current.usedBits=initial.usedBits
  flag : current.naturals 23=0 ∨ current.naturals 23=1
  naturals : ∀r,SuffixStableNative r.val  →  current.naturals r=initial.naturals r
  reals : ∀r,r.val<16 ∨ 28 ≤ r.val  →  current.reals r=initial.reals r
  memory : ∀addr,SuffixOutside p addr  →  current.memory addr=initial.memory addr

theorem SuffixTotalReturn.prepend (k : LocalSplitKernel) (s t u : MachineState (levelProgram k))
    (b : ℕ) (p : SuffixData) (f : SuffixCallFrame k s t) (h : SuffixTotalReturn k t u b p)
    (hm : ∀addr,SuffixOutside p addr  →  t.memory addr=s.memory addr) : SuffixTotalReturn k s u b p :=
  ⟨h.pc,h.status,h.precision,h.bits.trans f.bits,h.flag,
    fun r hr=>(h.naturals r hr).trans (f.naturals r hr.1),
    fun r hr=>(h.reals r hr).trans (f.reals r hr),
    fun addr ha=>(h.memory addr ha).trans (hm addr ha)⟩

theorem suffix_exception_return (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (b : ℕ) (p : SuffixData) (ctx : SuffixContext k s b p) :
    SuffixTotalReturn k s (exceptionFlagAfter k s) b p := by
  refine ⟨rfl,ctx.status,ctx.precision,rfl,Or.inr ?_,?_,fun _ _=>rfl,fun _ _=>rfl⟩
  · simp [exceptionFlagAfter]
  · intro r hr
    have diff : r ≠ 23:=by intro h;have hv:=congrArg Fin.val h;change r.val=23 at hv;exact hr.2.2.1 hv
    simp [exceptionFlagAfter,Function.update_apply,diff]

theorem suffix_success_return (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (b : ℕ) (p : SuffixData) (ctx : SuffixContext k s b p) :
    SuffixTotalReturn k s (swapOutputsAfter k s) b p := by
  refine ⟨rfl,ctx.status,ctx.precision,rfl,Or.inl ?_,?_,fun _ _=>rfl,fun _ _=>rfl⟩
  · simpa [swapOutputsAfter,Function.update_apply,Fin.ext_iff,level_extraNaturals] using ctx.flag
  · intro r hr
    have h9 : r ≠ 9:=by intro h;have hv:=congrArg Fin.val h;change r.val=9 at hv;exact hr.2.1 hv
    have h53 : r ≠ 53:=by intro h;have hv:=congrArg Fin.val h;change r.val=53 at hv;exact hr.2.2.2.1 hv
    have h54 : r ≠ 54:=by intro h;have hv:=congrArg Fin.val h;change r.val=54 at hv;exact hr.2.2.2.2.1 hv
    have h55 : r ≠ 55:=by intro h;have hv:=congrArg Fin.val h;change r.val=55 at hv;exact hr.2.2.2.2.2.1 hv
    have h57 : r ≠ 57:=by intro h;have hv:=congrArg Fin.val h;change r.val=57 at hv;exact hr.2.2.2.2.2.2 hv
    simp [swapOutputsAfter,Function.update_apply,h9,h53,h54,h55,h57]

theorem SuffixTotalReturn.counters (k : LocalSplitKernel) (s t : MachineState (levelProgram k))
    (b : ℕ) (p : SuffixData) (h : SuffixTotalReturn k s t b p) : CounterFrame k s t :=
  ⟨h.naturals 58 (by change SuffixStableNative 58;unfold SuffixStableNative;decide),
    h.naturals 59 (by change SuffixStableNative 59;unfold SuffixStableNative;decide)⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
