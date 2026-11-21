module
public import Schur.LocalSplitRequestReservation
public import Schur.LocalSplitEntryBitCheckpoint
public import Schur.LocalSplitNormalDescriptorCharges
public import Schur.LocalSplitReservedDescriptorCharges
public import Schur.DescriptorTrace
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem source_descriptor_charge_eq (s : MachineState splitProgram) :
    descriptorCharge 3219 128 132 s=splitDescriptorCharge s := by
  by_cases h:s.status=.running ∧s.pc=3219
  · simp only [descriptorCharge,splitDescriptorCharge,if_pos h]
  · simp only [descriptorCharge,splitDescriptorCharge,if_neg h]

structure SplitDescriptorTrace {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (p : SplitData) (used steps : ℕ) : Prop where
  charge : traceSum (descriptorCharge 3219 128 132) A tape s steps≤
    if (runFrom splitProgram A tape s steps).naturals 134=0 then
      (runFrom splitProgram A tape s steps).naturals 135-used else p.cap-used
  fit : ∀i,i<steps→(runFrom splitProgram A tape s i).status=.running→
    (runFrom splitProgram A tape s i).pc=3219→
    (runFrom splitProgram A tape s i).usedBits+
      ((runFrom splitProgram A tape s i).naturals 128*
        (runFrom splitProgram A tape s i).naturals 132)*(p.width+p.width)≤cap

theorem split_descriptor_trace {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used steps : ℕ)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hdecode : 2*p.m+1<2^b) (hpc : s.pc=0) (h : SplitInputs s b p used)
    (storage : StorageInvariant s) (hsep : p.input+2*p.m*p.m≤p.work)
    (normal : SplitNormalCounters s (runFrom splitProgram A tape s steps) p used)
    (bitRoom : s.usedBits+2*p.width*(p.cap-used)≤cap) :
    SplitDescriptorTrace A tape s p used steps := by
  constructor
  · have chargeEq:(descriptorCharge (P:=splitProgram) 3219 128 132)=splitDescriptorCharge:=by
      funext t;exact source_descriptor_charge_eq t
    rw [chargeEq,traceSum_eq_fin]
    by_cases flag:(runFrom splitProgram A tape s steps).naturals 134=0
    · simp only [if_pos flag]
      apply split_normal_descriptor_charge_sum_le_of_nonfull A tape s p used steps steps le_rfl h.order normal flag
      intro i descriptor running
      have raw:=split_descriptor_reservation A tape s hpc i.val descriptor running
      have mframe:(runFrom splitProgram A tape s i.val).naturals 128=p.m:=
        (split_protected_natural_frame A tape s i.val 128 (by norm_num [ProtectedSplitNatural])).trans h.order
      simpa only [mframe] using raw.2
    · simp only [if_neg flag]
      apply split_descriptor_charge_sum_le_of_reservation A tape s used p.cap steps h.used h.cap
      intro i descriptor running
      exact (split_descriptor_reservation A tape s hpc i.val descriptor running).1
  · intro i _ running descriptor
    have raw:=split_descriptor_reservation A tape s hpc i descriptor running
    have inputs:=split_inputs_at_descriptor A tape s i descriptor
    have reservation:used+(runFrom splitProgram A tape s i).naturals 128*
        (runFrom splitProgram A tape s i).naturals 132≤p.cap:=by
      simpa only [inputs.2.1,inputs.2.2,h.used,h.cap] using raw.1
    have count:(runFrom splitProgram A tape s i).naturals 128*
        (runFrom splitProgram A tape s i).naturals 132≤p.cap-used:=by omega
    have bits:=split_descriptor_bits A tape s b p used hb hm hsmall hdecode hpc h storage hsep i descriptor running
    calc
      (runFrom splitProgram A tape s i).usedBits+
          ((runFrom splitProgram A tape s i).naturals 128*(runFrom splitProgram A tape s i).naturals 132)*(p.width+p.width)=
          s.usedBits+2*p.width*((runFrom splitProgram A tape s i).naturals 128*(runFrom splitProgram A tape s i).naturals 132):=by rw [bits];ring
      _≤s.usedBits+2*p.width*(p.cap-used):=Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _
      _≤cap:=bitRoom

#print axioms source_descriptor_charge_eq
#print axioms split_descriptor_trace
end SchurFormal.LocalSplitVM.RequestFlow
