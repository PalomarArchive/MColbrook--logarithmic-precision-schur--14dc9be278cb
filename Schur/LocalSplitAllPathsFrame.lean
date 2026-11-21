module
public import Schur.LocalSplitLateControl
public import Schur.LocalSplitLateFrame
public import Schur.QRStorageFrame
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

structure SplitLateReturn (initial current : MachineState splitProgram)
    (b : ℕ) (p : SplitData) (used : ℕ) : Prop where
  inputs : SplitInputs current b p used
  pc : current.pc=5999
  bits : current.usedBits=initial.usedBits
  flag : current.naturals 134=0 ∨ current.naturals 134=1
  identity : current.naturals 133=0
  rank : current.naturals 132=initial.naturals 132
  storage : StorageInvariant current
  memory : ∀a,(a<p.basis ∨ p.basis+2*p.m*p.m≤a) →
    (a<p.work ∨ envelope p.work p.m≤a) → current.memory a=initial.memory a

theorem split_rejected_inputs (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitInputs s b p used) : SplitInputs (splitRejected s) b p used := by
  have unchanged : ∀r : Fin 192,r ≠ 134 →
      (splitRejected s).naturals r=s.naturals r := by
    intro r hr
    simp [splitRejected,Function.update_apply,hr]
  refine ⟨h.status,h.precision,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.cut,h.threshold,h.logTwo,h.pi⟩
  · exact (unchanged 128 (by decide)).trans h.order
  · exact (unchanged 129 (by decide)).trans h.input
  · exact (unchanged 130 (by decide)).trans h.basis
  · exact (unchanged 131 (by decide)).trans h.work
  · exact (unchanged 135 (by decide)).trans h.used
  · exact (unchanged 136 (by decide)).trans h.cap
  · exact (unchanged 137 (by decide)).trans h.count
  · exact (unchanged 138 (by decide)).trans h.width
  · exact (unchanged 139 (by decide)).trans h.terms
  · exact (unchanged 140 (by decide)).trans h.ell
  · exact (unchanged 143 (by decide)).trans h.horizontal

theorem split_rejected_late_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (phase : SplitGuardPhase) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (storage : StorageInvariant s)
    (hpc : s.pc=splitGuardReturn phase) (hflag : s.naturals (splitGuardFlag phase)≠0) :
    SplitLateReturn s (splitRejected s) b p used := by
  have execution:=split_guard_rejected_steps A tape s phase hpc h.status h.zero hflag
  have st:=runFrom_storageInvariant splitProgram A tape s storage 3
  rw [execution] at st
  refine ⟨split_rejected_inputs s b p used h.toSplitInputs,rfl,rfl,Or.inr ?_,?_,?_,st,fun _ _ _=>rfl⟩
  · simp [splitRejected]
  · simpa [splitRejected,Function.update_apply] using h.identity
  · simp [splitRejected,Function.update_apply]

theorem SplitLateReturn.prepend (s t u : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (f : SplitCallFrame s t) (h : SplitLateReturn t u b p used)
    (hm : ∀a,(a<p.basis ∨ p.basis+2*p.m*p.m≤a) →
      (a<p.work ∨ envelope p.work p.m≤a) → t.memory a=s.memory a) : SplitLateReturn s u b p used :=
  ⟨h.inputs,h.pc,h.bits.trans f.bits,h.flag,h.identity,
    h.rank.trans (f.naturals 132 (by decide)),h.storage,
    fun a ha hw=>(h.memory a ha hw).trans (hm a ha hw)⟩

theorem split_late_success_return (s t : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (f : SplitCallFrame s t) (hpc : t.pc=5999)
    (storage : StorageInvariant t)
    (hm : ∀a,(a<p.basis ∨ p.basis+2*p.m*p.m≤a) →
      (a<p.work ∨ envelope p.work p.m≤a) → t.memory a=s.memory a) : SplitLateReturn s t b p used := by
  have ctx:=split_threshold_context_call s t b p used h f
  exact ⟨ctx.toSplitInputs,hpc,f.bits,Or.inl ctx.flag,ctx.identity,f.naturals 132 (by decide),storage,hm⟩

end SchurFormal.LocalSplitVM
