module
public import Schur.BFSRepeatPhases
public import Schur.DescriptorTrace
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem repeat_control_prefix_small {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k)) (hs : s.status=.running)
    (i : ℕ)
    (position : (s.pc=repeatLabel k 0 (by decide) ∧ i<4) ∨
      (s.pc=repeatLabel k 4 (by decide) ∧ i<4) ∨
      (s.pc=repeatLabel k 10 (by decide) ∧ i<2)) :
    (runFrom (repeatProgram k) A tape s i).pc.val<20 := by
  rcases position with ⟨pc,hi⟩|⟨pc,hi⟩|⟨pc,hi⟩
  · interval_cases i <;> simp [runFrom,transition,pc,hs]
  · by_cases scalar:s.naturals 8=s.naturals 0
    all_goals by_cases depth:s.naturals 58<s.naturals 59
    all_goals interval_cases i <;> simp [runFrom,transition,pc,hs,scalar,depth]
    all_goals split_ifs <;> simp
  · by_cases flag:s.naturals 23=s.naturals 30
    all_goals interval_cases i <;> simp [runFrom,transition,pc,hs,flag]

theorem repeat_control_trace_zero {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k)) (hs : s.status=.running)
    (hook : Fin ((repeatProgram k).extraLabels+1))
    (rows cols : Fin ((repeatProgram k).extraNaturals+3)) (wordBits steps : ℕ)
    (high : 20≤hook.val)
    (position : (s.pc=repeatLabel k 0 (by decide) ∧ steps≤4) ∨
      (s.pc=repeatLabel k 4 (by decide) ∧ steps≤4) ∨
      (s.pc=repeatLabel k 10 (by decide) ∧ steps≤2)) :
    traceSum (descriptorCharge hook rows cols) A tape s steps=0 ∧
      traceAll (descriptorFits hook rows cols wordBits cap) A tape s steps := by
  have avoid : ∀i,i<steps → (runFrom (repeatProgram k) A tape s i).pc≠hook := by
    intro i hi eq
    have small:=repeat_control_prefix_small k A tape s hs i (by
      rcases position with ⟨pc,h⟩|⟨pc,h⟩|⟨pc,h⟩
      · exact Or.inl ⟨pc,by omega⟩
      · exact Or.inr (Or.inl ⟨pc,by omega⟩)
      · exact Or.inr (Or.inr ⟨pc,by omega⟩))
    rw [eq] at small
    omega
  exact ⟨traceSum_zero_of_no_hook hook rows cols A tape s steps avoid,
    traceAll_fits_of_no_hook hook rows cols wordBits A tape s steps avoid⟩

end SchurFormal.BFSRepeatVM

