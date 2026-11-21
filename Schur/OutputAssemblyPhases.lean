module
public import Schur.OutputAssemblyCodes
public section
namespace SchurFormal.OutputAssemblyVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

theorem output_constant_zero:outputProgram.constants 0=0:=rfl
theorem output_constant_one:outputProgram.constants 1=1:=rfl

@[expose] noncomputable def outputZeroStart (s:MachineState outputProgram) (b:ℕ):MachineState outputProgram:=
  let nn:=Function.update (Function.update s.naturals 3 (s.naturals 44*4)) 4 (s.naturals 36)
  {s with pc:=100,naturals:=nn,reals:=Function.update s.reals 0 (roundBits b 0)}

theorem output_zero_start_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (b:ℕ) (hpc:s.pc=5) (hs:s.status=.running)
    (hp:s.precision=some b) (hmode:s.naturals 33=0) (hz:s.naturals 40=0) (hfour:s.naturals 43=4):
    runFrom outputProgram A tape s 4=outputZeroStart s b:=by
  apply output_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hmode,hz,hfour,output_code_5,output_code_10,
    output_code_11,output_code_12,outputZeroStart,naturalOperation,output_constant_zero]

@[expose] noncomputable def outputDiagonalStart (s:MachineState outputProgram) (b:ℕ):MachineState outputProgram:=
  let n0:=Function.update s.naturals 3 (s.naturals 32)
  let n1:=Function.update n0 4 (s.naturals 36)
  let n2:=Function.update n1 46 (s.naturals 32+1)
  let n3:=Function.update n2 5 ((s.naturals 32+1)*4)
  {s with pc:=120,naturals:=n3,reals:=Function.update s.reals 0 (roundBits b 1)}

theorem output_diagonal_start_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (b:ℕ) (hpc:s.pc=110) (hs:s.status=.running)
    (hp:s.precision=some b) (hz:s.naturals 40=0) (ho:s.naturals 41=1) (hfour:s.naturals 43=4):
    runFrom outputProgram A tape s 6=outputDiagonalStart s b:=by
  apply output_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hz,ho,hfour,output_code_110,output_code_20,
    output_code_21,output_code_22,output_code_23,output_code_24,outputDiagonalStart,naturalOperation,
    output_constant_one]

@[expose] def outputCopyStart (s:MachineState outputProgram) (side:Fin 2):MachineState outputProgram:=
  let n0:=Function.update s.naturals 3 (s.naturals 44)
  let n1:=Function.update n0 4 1
  let n2:=Function.update n1 5 (if side=0 then s.naturals 34 else s.naturals 35)
  let n3:=Function.update n2 6 (s.naturals 36)
  let n4:=Function.update n3 7 1
  let n5:=Function.update n4 8 2
  let n6:=Function.update n5 9 0
  let n7:=Function.update n6 10 0
  let n8:=Function.update n7 11 0
  let n9:=Function.update n8 12 side.val
  {s with pc:=(if side=0 then 150 else 200),naturals:=n9}

theorem output_q_start_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (hpc:s.pc=5) (hs:s.status=.running)
    (hmode:s.naturals 33≠0) (hz:s.naturals 40=0) (ho:s.naturals 41=1) (ht:s.naturals 42=2):
    runFrom outputProgram A tape s 11=outputCopyStart s 0:=by
  apply output_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hmode,hz,ho,ht,output_code_5,
    output_code_40,output_code_41,output_code_42,output_code_43,output_code_44,
    output_code_45,output_code_46,output_code_47,output_code_48,output_code_49,
    outputCopyStart,naturalOperation]

theorem output_t_start_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (hpc:s.pc=190) (hs:s.status=.running)
    (hz:s.naturals 40=0) (ho:s.naturals 41=1) (ht:s.naturals 42=2):
    runFrom outputProgram A tape s 11=outputCopyStart s 1:=by
  apply output_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,ho,ht,output_code_190,
    output_code_50,output_code_51,output_code_52,output_code_53,output_code_54,
    output_code_55,output_code_56,output_code_57,output_code_58,output_code_59,
    outputCopyStart,naturalOperation]

theorem output_zero_start_context (s:MachineState outputProgram) (b n mode qbase tbase outbase:ℕ)
    (h:OutputContext s b n mode qbase tbase outbase):
    OutputContext (outputZeroStart s b) b n mode qbase tbase outbase:=by
  constructor <;> simp [outputZeroStart,h.status,h.precision,h.order,h.mode,h.qbase,h.tbase,h.outbase,
    h.zero,h.one,h.two,h.four,h.entries]

theorem output_diagonal_start_context (s:MachineState outputProgram) (b n mode qbase tbase outbase:ℕ)
    (h:OutputContext s b n mode qbase tbase outbase):
    OutputContext (outputDiagonalStart s b) b n mode qbase tbase outbase:=by
  constructor <;> simp [outputDiagonalStart,h.status,h.precision,h.order,h.mode,h.qbase,h.tbase,h.outbase,
    h.zero,h.one,h.two,h.four,h.entries]

theorem output_copy_start_context (s:MachineState outputProgram) (b n mode qbase tbase outbase:ℕ)
    (side:Fin 2) (h:OutputContext s b n mode qbase tbase outbase):
    OutputContext (outputCopyStart s side) b n mode qbase tbase outbase:=by
  constructor <;> simp [outputCopyStart,h.status,h.precision,h.order,h.mode,h.qbase,h.tbase,h.outbase,
    h.zero,h.one,h.two,h.four,h.entries]

end SchurFormal.OutputAssemblyVM
