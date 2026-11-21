module
public import Schur.OutputAssemblyProgram
public section
namespace SchurFormal.OutputAssemblyVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

@[expose] def OutputControl (pc:Fin 251):Prop:=
  pc.val<100 ∨ (111≤pc.val ∧ pc.val<120) ∨ (131≤pc.val ∧ pc.val<150) ∨
    (191≤pc.val ∧ pc.val<200) ∨ 241≤pc.val

local instance outputControl_decidable (pc:Fin 251):Decidable (OutputControl pc):=by
  unfold OutputControl
  infer_instance

theorem output_control_code (pc:Fin 251) (hpc:OutputControl pc) :
    outputProgram.code pc=outputFallback pc:=by
  have h:∀block∈outputBlocks,∀i,block.labels i≠pc:=by
    intro block hb i he
    simp only [outputBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl
    · have hv:=congrArg Fin.val he
      change 100+i.val=pc.val at hv
      have hi:i.val<11:=i.isLt
      unfold OutputControl at hpc
      omega
    · have hv:=congrArg Fin.val he
      change 120+i.val=pc.val at hv
      have hi:i.val<11:=i.isLt
      unfold OutputControl at hpc
      omega
    · have hv:=congrArg Fin.val he
      change 150+i.val=pc.val at hv
      have hi:i.val<41:=i.isLt
      unfold OutputControl at hpc
      omega
    · have hv:=congrArg Fin.val he
      change 200+i.val=pc.val at hv
      have hi:i.val<41:=i.isLt
      unfold OutputControl at hpc
      omega
  have h0:blockCodeAt outputZero pc=none:=blockCodeAt_none _ _ (h _ (by simp [outputBlocks]))
  have h1:blockCodeAt outputDiagonal pc=none:=blockCodeAt_none _ _ (h _ (by simp [outputBlocks]))
  have h2:blockCodeAt outputQ pc=none:=blockCodeAt_none _ _ (h _ (by simp [outputBlocks]))
  have h3:blockCodeAt outputT pc=none:=blockCodeAt_none _ _ (h _ (by simp [outputBlocks]))
  change linkedCode outputFallback [outputZero,outputDiagonal,outputQ,outputT] pc=_
  simp only [linkedCode,h0,h1,h2,h3,Option.getD_none]

theorem output_return_code (before after:List (FiniteBlock outputShape)) (block:FiniteBlock outputShape)
    (heq:outputBlocks=before++block::after):
    outputProgram.code (block.labels block.returnLabel)=.jump block.continuation:=by
  change linkedCode outputFallback outputBlocks (block.labels block.returnLabel)=_
  rw [heq]
  exact linkedCode_return outputFallback before after block (output_prefix_disjoint before after block heq)

theorem output_code_110:outputProgram.code 110=.jump 20:=
  output_return_code [] [outputDiagonal,outputQ,outputT] outputZero rfl
theorem output_code_130:outputProgram.code 130=.jump 250:=
  output_return_code [outputZero] [outputQ,outputT] outputDiagonal rfl
theorem output_code_190:outputProgram.code 190=.jump 50:=
  output_return_code [outputZero,outputDiagonal] [outputT] outputQ rfl
theorem output_code_240:outputProgram.code 240=.jump 250:=
  output_return_code [outputZero,outputDiagonal,outputQ] [] outputT rfl
theorem output_code_250:outputProgram.code 250=.halt 36:=output_control_code 250 (by decide)

theorem output_state_ext {s t:MachineState outputProgram}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals) (hm:s.memory=t.memory)
    (hp:s.precision=t.precision) (hb:s.usedBits=t.usedBits) (hs:s.status=t.status):s=t:=by
  cases s;cases t;simp_all

structure OutputContext (s:MachineState outputProgram) (b n mode qbase tbase outbase:ℕ):Prop where
  status:s.status=.running
  precision:s.precision=some b
  order:s.naturals 32=n
  mode:s.naturals 33=mode
  qbase:s.naturals 34=qbase
  tbase:s.naturals 35=tbase
  outbase:s.naturals 36=outbase
  zero:s.naturals 40=0
  one:s.naturals 41=1
  two:s.naturals 42=2
  four:s.naturals 43=4
  entries:s.naturals 44=n*n

@[expose] def outputInitialize (s:MachineState outputProgram):MachineState outputProgram:=
  let a:=Function.update s.naturals 40 0
  let c:=Function.update a 41 1
  let d:=Function.update c 42 2
  let e:=Function.update d 43 4
  let f:=Function.update e 44 (s.naturals 32*s.naturals 32)
  {s with pc:=5,naturals:=f}

theorem output_initialize_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (hpc:s.pc=0) (hs:s.status=.running):
    runFrom outputProgram A tape s 5=outputInitialize s:=by
  have c0:=output_control_code 0 (by decide)
  have c1:=output_control_code 1 (by decide)
  have c2:=output_control_code 2 (by decide)
  have c3:=output_control_code 3 (by decide)
  have c4:=output_control_code 4 (by decide)
  apply output_state_ext
  all_goals simp [runFrom,transition,hpc,hs,c0,c1,c2,c3,c4,outputFallback,outputInitialize,naturalOperation]

theorem output_initialize_context (s:MachineState outputProgram) (b n mode qbase tbase outbase:ℕ)
    (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hm:s.naturals 33=mode) (hq:s.naturals 34=qbase)
    (ht:s.naturals 35=tbase) (ho:s.naturals 36=outbase):
    OutputContext (outputInitialize s) b n mode qbase tbase outbase:=by
  constructor <;> simp [outputInitialize,hs,hp,hn,hm,hq,ht,ho]

end SchurFormal.OutputAssemblyVM
