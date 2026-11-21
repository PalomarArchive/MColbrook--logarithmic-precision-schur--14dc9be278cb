module
public import Schur.LocalSplitDescriptorRegisterFrame
public import Schur.LocalSplitDescriptorCharges
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem split_descriptor_charge_sum_le_of_reservation {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (used entryCap limit : ℕ)
    (initialUsed : s.naturals 135=used) (initialCap : s.naturals 136=entryCap)
    (reservation : ∀i : Fin limit,(runFrom splitProgram A tape s i.val).pc=3219→
      (runFrom splitProgram A tape s i.val).status=.running→
      (runFrom splitProgram A tape s i.val).naturals 135+
        (runFrom splitProgram A tape s i.val).naturals 128*
        (runFrom splitProgram A tape s i.val).naturals 132≤
          (runFrom splitProgram A tape s i.val).naturals 136) :
    (∑i : Fin limit,splitDescriptorCharge (runFrom splitProgram A tape s i.val))≤entryCap-used := by
  apply split_descriptor_charge_sum_le A tape s limit (entryCap-used)
  intro i status descriptor
  have frame:=split_inputs_at_descriptor A tape s i.val descriptor
  have checked:=reservation i descriptor status
  rw [frame.2.1,frame.2.2,initialUsed,initialCap] at checked
  omega

#print axioms split_descriptor_charge_sum_le_of_reservation
end SchurFormal.LocalSplitVM.RequestFlow
