module
public import Schur.OutputAssemblyNaturalBounds
public section
namespace SchurFormal.OutputAssemblyVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem output_initial_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (b n qbase tbase base M:ℕ)
    (hn0:1≤n) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hmode:s.naturals 33=0)
    (hq:s.naturals 34=qbase) (ht:s.naturals 35=tbase) (ho:s.naturals 36=base)
    (hM:4≤M) (hNat:∀r,s.naturals r≤M) (hend:base+4*(n+1)*n≤M):
    (∀r,(runFrom outputProgram A tape s (16*n^2+5*n+22)).naturals r≤M) ∧
      ∀t,t≤16*n^2+5*n+22 → ∀r,(runFrom outputProgram A tape s t).naturals r≤M^(2^20):=by
  have h2:2≤M:=by omega
  have ns:n*n≤M:=by nlinarith
  have n4:4*(n*n)≤M:=by nlinarith
  have stride:4*(n+1)≤M:=by nlinarith
  let p:=outputInitialize s
  have cp:OutputContext p b n 0 qbase tbase base:=
    output_initialize_context s b n 0 qbase tbase base hs hp hn hmode hq ht ho
  have eInit:=output_initialize_steps A tape s hpc hs
  have np:=output_initialize_naturals s n M hn hM hNat ns
  have ip:=output_control_prefix_naturals A tape s M 5 (by decide) hM hNat
  let z:=outputZeroStart p b
  have cz:OutputContext z b n 0 qbase tbase base:=output_zero_start_context p b n 0 qbase tbase base cp
  have eZero:=output_zero_start_steps A tape p b rfl cp.status cp.precision cp.mode cp.zero cp.four
  have nz:=output_zero_start_naturals p b n M cp.entries np n4
  have zp:=output_control_prefix_naturals A tape p M 4 (by decide) hM np
  have z3:z.naturals 3=4*n*n:=by simp [z,outputZeroStart,cp.entries];ring
  have z4:z.naturals 4=base:=by simp [z,outputZeroStart,cp.outbase]
  let q:=runFrom outputProgram A tape z (4*(4*n*n)+3)
  have hqCall:=output_fill_call A tape z (4*n*n) base rfl cz.status z3 z4
  have cq:OutputContext q b n 0 qbase tbase base:=output_call_context z q b n 0 qbase tbase base cz hqCall.1
  have nqCall:=linked_fill_natural_bounds outputZeroEmbedding (fun _ h=>h) A tape z
    (4*n*n) base M rfl cz.status z3 z4 h2 nz (by nlinarith)
  have qPrefix:∀t,t≤4*(4*n*n)+3 → ∀r,(runFrom outputProgram A tape z t).naturals r≤M^(2^20):=by
    intro t ht r
    exact (nqCall.1 t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  let r:=outputDiagonalStart q b
  have cr:OutputContext r b n 0 qbase tbase base:=output_diagonal_start_context q b n 0 qbase tbase base cq
  have eDiagonal:=output_diagonal_start_steps A tape q b hqCall.2.1 cq.status cq.precision cq.zero cq.one cq.four
  have nr:=output_diagonal_start_naturals q b n M cq.order nqCall.2 stride
  have rp:=output_control_prefix_naturals A tape q M 6 (by decide) hM nqCall.2
  have r3:r.naturals 3=n:=by simp [r,outputDiagonalStart,cq.order]
  have r4:r.naturals 4=base:=by simp [r,outputDiagonalStart,cq.outbase]
  have r5:r.naturals 5=4*(n+1):=by simp [r,outputDiagonalStart,cq.order,Nat.mul_comm]
  let u:=runFrom outputProgram A tape r (5*n+3)
  have hu:=output_diagonal_call A tape r n base (4*(n+1)) rfl cr.status r3 r4 r5
  have cu:OutputContext u b n 0 qbase tbase base:=output_call_context r u b n 0 qbase tbase base cr hu.1
  have upc:u.pc=130:=hu.2.1
  have nuCall:=linked_strided_fill_natural_bounds outputDiagonalEmbedding (fun _ h=>h)
    A tape r n base (4*(n+1)) M rfl cr.status r3 r4 r5 h2 nr hend
  have uPrefix:∀t,t≤5*n+3 → ∀j,(runFrom outputProgram A tape r t).naturals j≤M^(2^20):=by
    intro t ht j
    exact (nuCall.1 t ht j).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have eReturn:runFrom outputProgram A tape u 1={u with pc:=250}:=by
    apply output_state_ext
    all_goals simp [runFrom,transition,upc,cu.status,output_code_130]
  have cost:16*n^2+5*n+22=5+(4+((4*(4*n*n)+3)+(6+((5*n+3)+1)))):=by ring
  have he:runFrom outputProgram A tape s (16*n^2+5*n+22)={u with pc:=250}:=by
    rw [cost,runFrom_add,eInit,runFrom_add,eZero,runFrom_add,runFrom_add,eDiagonal,runFrom_add,eReturn]
  refine ⟨?_,?_⟩
  · rw [he];exact nuCall.2
  · rw [cost]
    exact prefix_naturals_append A tape s p 5 _ _ eInit ip
      (prefix_naturals_append A tape p z 4 _ _ eZero zp
        (prefix_naturals_append A tape z q _ _ _ rfl qPrefix
          (prefix_naturals_append A tape q r 6 _ _ eDiagonal rp
            (prefix_naturals_append A tape r u _ 1 _ rfl uPrefix
              (output_control_prefix_naturals A tape u M 1 (by decide) hM nuCall.2)))))

end SchurFormal.OutputAssemblyVM
