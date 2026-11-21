module
public import Schur.LocalSplitDescriptorUnique
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def splitDescriptorCharge (s : MachineState splitProgram) : ℕ :=
  if s.status=.running ∧s.pc=3219 then s.naturals 128*s.naturals 132 else 0

theorem split_descriptor_charge_sum_le {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (limit budget : ℕ)
    (hbound : ∀i : Fin limit,(runFrom splitProgram A tape s i.val).status=.running→
      (runFrom splitProgram A tape s i.val).pc=3219→
      (runFrom splitProgram A tape s i.val).naturals 128*
        (runFrom splitProgram A tape s i.val).naturals 132≤budget) :
    (∑i : Fin limit,splitDescriptorCharge (runFrom splitProgram A tape s i.val))≤budget := by
  classical
  by_cases hit:∃i : Fin limit,(runFrom splitProgram A tape s i.val).status=.running ∧
      (runFrom splitProgram A tape s i.val).pc=3219
  · obtain ⟨i,status,pc⟩:=hit
    have other (j : Fin limit) (different:j≠i) :splitDescriptorCharge (runFrom splitProgram A tape s j.val)=0:=by
      unfold splitDescriptorCharge
      split_ifs with h
      · have equal:=descriptor_index_unique A tape s i.val j.val pc status h.2 h.1
        exact False.elim (different (Fin.ext equal.symm))
      · rfl
    rw [Finset.sum_eq_single i]
    · simpa only [splitDescriptorCharge,status,pc,and_self,ite_true] using hbound i status pc
    · intro j _ different;exact other j different
    · simp
  · have none:∀i : Fin limit,¬((runFrom splitProgram A tape s i.val).status=.running ∧
        (runFrom splitProgram A tape s i.val).pc=3219):=by
      intro i h;exact hit ⟨i,h⟩
    have sumZero:(∑i : Fin limit,splitDescriptorCharge (runFrom splitProgram A tape s i.val))=0:=by
      apply Finset.sum_eq_zero
      intro i _
      simp only [splitDescriptorCharge,if_neg (none i)]
    rw [sumZero]
    exact Nat.zero_le budget

#print axioms split_descriptor_charge_sum_le
end SchurFormal.LocalSplitVM.RequestFlow
