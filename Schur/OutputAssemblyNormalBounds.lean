module
public import Schur.OutputAssemblyNaturalBounds
public import Schur.OutputAssemblyNormal
public section
namespace SchurFormal.OutputAssemblyVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem output_normal_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (b n mode qbase tbase base M:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hmode:s.naturals 33=mode) (hmode0:mode≠0)
    (hq:s.naturals 34=qbase) (ht:s.naturals 35=tbase) (ho:s.naturals 36=base)
    (hM:4≤M) (hNat:∀r,s.naturals r≤M) (hend:base+4*n*n≤M):
    (∀r,(runFrom outputProgram A tape s (48*n^2+38)).naturals r≤M) ∧
      ∀t,t≤48*n^2+38 → ∀r,(runFrom outputProgram A tape s t).naturals r≤M^(2^20):=by
  have h2:2≤M:=by omega
  have ns:n*n≤M:=by nlinarith
  let p:=outputInitialize s
  have cp:OutputContext p b n mode qbase tbase base:=
    output_initialize_context s b n mode qbase tbase base hs hp hn hmode hq ht ho
  have eInit:=output_initialize_steps A tape s hpc hs
  have np:=output_initialize_naturals s n M hn hM hNat ns
  have ip:=output_control_prefix_naturals A tape s M 5 (by decide) hM hNat
  let q:=outputCopyStart p 0
  have cq:OutputContext q b n mode qbase tbase base:=output_copy_start_context p b n mode qbase tbase base 0 cp
  have eQ:=output_q_start_steps A tape p rfl cp.status (by rw [cp.mode];exact hmode0) cp.zero cp.one cp.two
  have iq:=output_copy_start_inputs p b n mode qbase tbase base 0 cp outputQEmbedding
    (by intro i;change 0+i.val=i.val;omega)
  have nq:=output_copy_start_naturals p 0 M h2 np
  have qp:=output_control_prefix_naturals A tape p M 11 (by decide) hM np
  let u:=runFrom outputProgram A tape q (24*(n*n)+5)
  have hu:=output_copy_call outputQEmbedding (by intro i;change 0+i.val=i.val;omega)
    (fun _ h=>h) A tape q (outputCopyConfig n qbase base 0) rfl iq
  have cu:OutputContext u b n mode qbase tbase base:=output_call_context q u b n mode qbase tbase base cq hu.1
  have upc:u.pc=190:=hu.2.1
  have nu:=linked_copy_natural_bounds outputQEmbedding (fun _ h=>h) A tape q
    (outputCopyConfig n qbase base 0) M rfl iq h2 nq (by change 0+1≤2;decide)
    (by dsimp [outputCopyConfig];nlinarith)
  let r:=outputCopyStart u 1
  have cr:OutputContext r b n mode qbase tbase base:=output_copy_start_context u b n mode qbase tbase base 1 cu
  have eT:=output_t_start_steps A tape u upc cu.status cu.zero cu.one cu.two
  have it:=output_copy_start_inputs u b n mode qbase tbase base 1 cu outputTEmbedding
    (by intro i;change 0+i.val=i.val;omega)
  have nr:=output_copy_start_naturals u 1 M h2 nu.2
  have rp:=output_control_prefix_naturals A tape u M 11 (by decide) hM nu.2
  let v:=runFrom outputProgram A tape r (24*(n*n)+5)
  have hv:=output_copy_call outputTEmbedding (by intro i;change 0+i.val=i.val;omega)
    (fun _ h=>h) A tape r (outputCopyConfig n tbase base 1) rfl it
  have cv:OutputContext v b n mode qbase tbase base:=output_call_context r v b n mode qbase tbase base cr hv.1
  have vpc:v.pc=240:=hv.2.1
  have nv:=linked_copy_natural_bounds outputTEmbedding (fun _ h=>h) A tape r
    (outputCopyConfig n tbase base 1) M rfl it h2 nr (by change 1+1≤2;decide)
    (by dsimp [outputCopyConfig];nlinarith)
  have eReturn:runFrom outputProgram A tape v 1={v with pc:=250}:=by
    apply output_state_ext
    all_goals simp [runFrom,transition,vpc,cv.status,output_code_240]
  have cost:48*n^2+38=5+(11+((24*(n*n)+5)+(11+((24*(n*n)+5)+1)))):=by ring
  have he:runFrom outputProgram A tape s (48*n^2+38)={v with pc:=250}:=by
    rw [cost,runFrom_add,eInit,runFrom_add,eQ,runFrom_add,runFrom_add,eT,runFrom_add,eReturn]
  refine ⟨?_,?_⟩
  · rw [he];exact nv.2
  · rw [cost]
    exact prefix_naturals_append A tape s p 5 _ _ eInit ip
      (prefix_naturals_append A tape p q 11 _ _ eQ qp
        (prefix_naturals_append A tape q u _ _ _ rfl nu.1
          (prefix_naturals_append A tape u r 11 _ _ eT rp
            (prefix_naturals_append A tape r v _ 1 _ rfl nv.1
              (output_control_prefix_naturals A tape v M 1 (by decide) hM nv.2)))))

end SchurFormal.OutputAssemblyVM
