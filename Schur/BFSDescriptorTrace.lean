module
public import Schur.DescriptorTrace
public import Schur.BFSActualPrograms
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false

@[expose] noncomputable def levelDescriptorCharge (s:MachineState actualLevelProgram):ℕ:=
  descriptorCharge 4419 192 196 s

@[expose] def levelDescriptorFits (wordBits cap:ℕ) (s:MachineState actualLevelProgram):Prop:=
  descriptorFits 4419 192 196 wordBits cap s

end SchurFormal.BFSLevelVM
