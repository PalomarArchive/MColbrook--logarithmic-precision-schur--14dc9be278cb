module
public import Schur.LocalSplitDescriptorRankFrame
public import Schur.LocalSplitDescriptorCharges
public import Schur.LocalSplitNormalCounters
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem split_normal_descriptor_charge_sum_le_of_nonfull {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (p : SplitData) (used finish limit : ℕ)
    (limitBound : limit≤finish) (order : s.naturals 128=p.m)
    (normal : SplitNormalCounters s (runFrom splitProgram A tape s finish) p used)
    (flag : (runFrom splitProgram A tape s finish).naturals 134=0)
    (nonfull : ∀i : Fin limit,(runFrom splitProgram A tape s i.val).pc=3219→
      (runFrom splitProgram A tape s i.val).status=.running→
      (runFrom splitProgram A tape s i.val).naturals 132≠p.m) :
    (∑i : Fin limit,splitDescriptorCharge (runFrom splitProgram A tape s i.val))≤
      (runFrom splitProgram A tape s finish).naturals 135-used := by
  apply split_descriptor_charge_sum_le A tape s limit
    ((runFrom splitProgram A tape s finish).naturals 135-used)
  intro i status descriptor
  have mframe:(runFrom splitProgram A tape s i.val).naturals 128=p.m:=
    (split_protected_natural_frame A tape s i.val 128 (by norm_num [ProtectedSplitNatural])).trans order
  rw [mframe]
  by_cases zero:(runFrom splitProgram A tape s i.val).naturals 132=0
  · simp only [zero,Nat.mul_zero]
    exact Nat.zero_le _
  · have notFull:=nonfull i descriptor status
    have rankFrame:=split_rank_between_descriptor_and_return A tape s i.val finish
      (Nat.le_trans (Nat.le_of_lt i.isLt) limitBound) descriptor status
    have entries:=normal.entries flag
    rw [rankFrame] at entries
    have nontrivial:¬((runFrom splitProgram A tape s i.val).naturals 132=0 ∨
        (runFrom splitProgram A tape s i.val).naturals 132=p.m):=by omega
    simp only [if_neg nontrivial] at entries
    rw [entries,Nat.add_sub_cancel_left]

#print axioms split_normal_descriptor_charge_sum_le_of_nonfull
end SchurFormal.LocalSplitVM.RequestFlow
