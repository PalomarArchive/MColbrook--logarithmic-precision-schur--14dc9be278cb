module
public import Schur.OutputAssemblyCalls
public import Schur.ExactRepresentation
public section
namespace SchurFormal.OutputAssemblyVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem output_context_pc (s:MachineState outputProgram) (b n mode qbase tbase outbase:ℕ)
    (h:OutputContext s b n mode qbase tbase outbase) (pc:Fin 251):
    OutputContext {s with pc:=pc} b n mode qbase tbase outbase:=
  ⟨h.status,h.precision,h.order,h.mode,h.qbase,h.tbase,h.outbase,h.zero,h.one,h.two,h.four,h.entries⟩

theorem output_initial_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (b n qbase tbase base:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hmode:s.naturals 33=0)
    (hq:s.naturals 34=qbase) (ht:s.naturals 35=tbase) (ho:s.naturals 36=base):
    let out:=runFrom outputProgram A tape s (16*n^2+5*n+22)
    OutputContext out b n 0 qbase tbase base ∧ out.pc=250 ∧ out.usedBits=s.usedBits ∧
      out.memory=initialOutputMemory s.memory base n (roundBits b 0) (roundBits b 1):=by
  let p:=outputInitialize s
  have cp:OutputContext p b n 0 qbase tbase base:=
    output_initialize_context s b n 0 qbase tbase base hs hp hn hmode hq ht ho
  have eInit:=output_initialize_steps A tape s hpc hs
  let z:=outputZeroStart p b
  have cz:OutputContext z b n 0 qbase tbase base:=output_zero_start_context p b n 0 qbase tbase base cp
  have eZero:=output_zero_start_steps A tape p b rfl cp.status cp.precision cp.mode cp.zero cp.four
  have z3:z.naturals 3=4*n*n:=by simp [z,outputZeroStart,cp.entries];ring
  have z4:z.naturals 4=base:=by simp [z,outputZeroStart,cp.outbase]
  let q:=runFrom outputProgram A tape z (4*(4*n*n)+3)
  have hqCall:=output_fill_call A tape z (4*n*n) base rfl cz.status z3 z4
  have cq:OutputContext q b n 0 qbase tbase base:=output_call_context z q b n 0 qbase tbase base cz hqCall.1
  let r:=outputDiagonalStart q b
  have cr:OutputContext r b n 0 qbase tbase base:=output_diagonal_start_context q b n 0 qbase tbase base cq
  have eDiagonal:=output_diagonal_start_steps A tape q b hqCall.2.1 cq.status cq.precision cq.zero cq.one cq.four
  have r3:r.naturals 3=n:=by simp [r,outputDiagonalStart,cq.order]
  have r4:r.naturals 4=base:=by simp [r,outputDiagonalStart,cq.outbase]
  have r5:r.naturals 5=4*(n+1):=by simp [r,outputDiagonalStart,cq.order,Nat.mul_comm]
  let u:=runFrom outputProgram A tape r (5*n+3)
  have hu:=output_diagonal_call A tape r n base (4*(n+1)) rfl cr.status r3 r4 r5
  have cu:OutputContext u b n 0 qbase tbase base:=output_call_context r u b n 0 qbase tbase base cr hu.1
  have upc:u.pc=130:=hu.2.1
  have eReturn:runFrom outputProgram A tape u 1={u with pc:=250}:=by
    apply output_state_ext
    all_goals simp [runFrom,transition,upc,cu.status,output_code_130]
  have cost:16*n^2+5*n+22=5+(4+((4*(4*n*n)+3)+(6+((5*n+3)+1)))):=by ring
  have he:runFrom outputProgram A tape s (16*n^2+5*n+22)={u with pc:=250}:=by
    rw [cost,runFrom_add,eInit,runFrom_add,eZero,runFrom_add,runFrom_add,eDiagonal,runFrom_add,eReturn]
  have hm:u.memory=initialOutputMemory s.memory base n (roundBits b 0) (roundBits b 1):=by
    funext a
    have hqm:q.memory a=if base≤a ∧ a<base+4*n*n then roundBits b 0 else s.memory a:=by
      have h:=hqCall.2.2 a
      change q.memory a=(if base≤a ∧ a<base+4*n*n then z.reals 0 else z.memory a) at h
      simpa [z,outputZeroStart,p,outputInitialize] using h
    have hum:=hu.2.2 a
    change u.memory a=(if ∃i,i<n ∧ a=base+4*(n+1)*i then roundBits b 1 else q.memory a) at hum
    rw [hum,hqm]
    rfl
  rw [he]
  exact ⟨output_context_pc u b n 0 qbase tbase base cu 250,rfl,
    hu.1.bits.trans hqCall.1.bits,hm⟩

theorem output_initial_matrices {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (b n qbase tbase base:ℕ) (hb:2≤b)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hmode:s.naturals 33=0)
    (hq:s.naturals 34=qbase) (ht:s.naturals 35=tbase) (ho:s.naturals 36=base):
    let out:=runFrom outputProgram A tape s (16*n^2+5*n+22)
    outputMatrix out.memory base n 0=1 ∧ outputMatrix out.memory base n 1=0:=by
  have h:=output_initial_entry A tape s b n qbase tbase base hpc hs hp hn hmode hq ht ho
  dsimp only
  rw [h.2.2.2]
  exact initialOutputMemory_matrices s.memory base (roundBits b 0) (roundBits b 1)
    (by simp [roundBits,realValue,floatZero])
    (by simpa only [zpow_zero] using roundBits_exact_powerTwo b hb 0)

end SchurFormal.OutputAssemblyVM
