module
public import Schur.MainRangeRequests
public import Schur.DescriptorTrace
public section
namespace SchurFormal.MainProof
open MainVM Operational AdaptiveHistory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

@[expose] noncomputable def mainDescriptorCharge (s:MachineState mainProgram):ℕ:=
  descriptorCharge (mainEmbedding_9.labels 4439) (mainN 192) (mainN 196) s

@[expose] def mainDescriptorFits (wordBits cap:ℕ) (s:MachineState mainProgram):Prop:=
  descriptorFits (mainEmbedding_9.labels 4439) (mainN 192) (mainN 196) wordBits cap s

theorem main_charge_eq_descriptor (s:MachineState mainProgram):
    rangeRequestCharge (mainRangeRequest s)=mainDescriptorCharge s:=
  main_range_request_charge s

theorem main_descriptor_fits_request (s:MachineState mainProgram) (q:RangeRequest)
    (width cap:ℕ) (request:mainRangeRequest s=some q)
    (fits:mainDescriptorFits (2*width) cap s):
    s.usedBits+(q.dimension*q.rank)*(width+width)≤cap:=by
  unfold mainRangeRequest at request
  split_ifs at request with hook
  · have equality:=Option.some.inj request
    have rows:q.dimension=s.naturals (mainN 192):=(congrArg RangeRequest.dimension equality).symm
    have cols:q.rank=s.naturals (mainN 196):=(congrArg RangeRequest.rank equality).symm
    rw [rows,cols]
    calc
      _=s.usedBits+(2*width)*(s.naturals (mainN 192)*s.naturals (mainN 196)):=by ring
      _≤cap:=fits hook.1 hook.2

end SchurFormal.MainProof
