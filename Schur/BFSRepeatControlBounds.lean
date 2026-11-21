module
public import Schur.BFSRepeatTermination
public import Schur.LoopPrefixTools
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem initialize_natural_reset (k : LocalSplitKernel) (s : MachineState (repeatProgram k))
    (M : ℕ) (hM : 2≤M) (hn : ∀r,s.naturals r≤M) :
    ∀r,(initializeAfter k s).naturals r≤M := by
  intro r
  simp only [initializeAfter,Function.update_apply]
  split_ifs <;> first | exact hn _ | omega

theorem level_entry_natural_reset (k : LocalSplitKernel) (s : MachineState (repeatProgram k))
    (M : ℕ) (hM : 2≤M) (hn : ∀r,s.naturals r≤M) :
    ∀r,(levelEntryAfter k s).naturals r≤M := by
  intro r
  simp only [levelEntryAfter,Function.update_apply]
  split_ifs
  · have h:=Nat.mod_lt (s.naturals 58) (show 0<2 by decide)
    omega
  · exact hn _

theorem continue_natural_reset (k : LocalSplitKernel) (s : MachineState (repeatProgram k))
    (M D : ℕ) (hn : ∀r,s.naturals r≤M) (level : s.naturals 58<D) (room : D≤M) :
    ∀r,(continueAfter k s).naturals r≤M := by
  intro r
  simp only [continueAfter,Function.update_apply]
  split_ifs <;> first | exact hn _ | omega

theorem reject_natural_reset (k : LocalSplitKernel) (s : MachineState (repeatProgram k))
    (M : ℕ) (hM : 1≤M) (hn : ∀r,s.naturals r≤M) :
    ∀r,(rejectAfter k s).naturals r≤M := by
  intro r
  simp only [rejectAfter,Function.update_apply]
  split_ifs <;> first | exact hn _ | omega

theorem repeat_short_natural_prefix {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (repeatProgram k)) (M : ℕ) (hM : 2≤M)
    (literal : NativeLiteralBound (repeatProgram k) M) (hn : ∀r,s.naturals r≤M)
    (steps : ℕ) (hsteps : steps≤128) :
    ∀t,t≤steps → ∀r,(runFrom (repeatProgram k) A tape s t).naturals r≤M^(2^128) := by
  intro t ht r
  exact runFrom_prefix_naturals_bound A tape s M 128 hM literal hn t (by omega) r

theorem repeat_depth_exit_state {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (repeatProgram k)) (D : ℕ) (h : RepeatLoopControl k s D)
    (notScalar : s.naturals 8≠s.naturals 0) (depth : D≤s.naturals 58) :
    runFrom (repeatProgram k) A tape s 3=rejectAfter k (scalarTestAfter k s) := by
  let mid:=scalarTestAfter k s
  have first:=scalar_test_steps k A tape s h.pc h.status
  have mpc:mid.pc=repeatLabel k 5 (by decide):=by simp [mid,scalarTestAfter,notScalar]
  have tail:=depth_reject_steps k A tape mid mpc h.status (h.depth.trans_le depth)
  change runFrom (repeatProgram k) A tape s (1+2)=_
  rw [runFrom_add,first,tail]

end SchurFormal.BFSRepeatVM
