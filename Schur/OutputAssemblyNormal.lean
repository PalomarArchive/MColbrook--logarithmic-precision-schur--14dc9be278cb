module
public import Schur.OutputAssemblyInitial
public section
namespace SchurFormal.OutputAssemblyVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem output_copy_start_inputs (s:MachineState outputProgram)
    (b n mode qbase tbase base:ℕ) (side:Fin 2)
    (h:OutputContext s b n mode qbase tbase base)
    (e:SubroutineEmbedding CopyVM.copyProgram outputProgram)
    (hn:∀i,(e.naturals i).val=i.val):
    CopyVM.Inputs (projectState e.toRegisterEmbedding 0 (outputCopyStart s side))
      (outputCopyConfig n (if side=0 then qbase else tbase) base side):=by
  have e3:e.naturals 3=(3:Fin 64):=Fin.ext (hn 3)
  have e4:e.naturals 4=(4:Fin 64):=Fin.ext (hn 4)
  have e5:e.naturals 5=(5:Fin 64):=Fin.ext (hn 5)
  have e6:e.naturals 6=(6:Fin 64):=Fin.ext (hn 6)
  have e7:e.naturals 7=(7:Fin 64):=Fin.ext (hn 7)
  have e8:e.naturals 8=(8:Fin 64):=Fin.ext (hn 8)
  have e9:e.naturals 9=(9:Fin 64):=Fin.ext (hn 9)
  have e10:e.naturals 10=(10:Fin 64):=Fin.ext (hn 10)
  have e11:e.naturals 11=(11:Fin 64):=Fin.ext (hn 11)
  have e12:e.naturals 12=(12:Fin 64):=Fin.ext (hn 12)
  constructor
  · exact h.status
  all_goals simp only [projectState,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,outputCopyStart,outputCopyConfig]
  all_goals simp [h.entries,h.qbase,h.tbase,h.outbase]

theorem output_copy_separated_before (n source target:ℕ) (side:Fin 2)
    (hbefore:source+2*n*n≤target):
    CopyVM.Separated (outputCopyConfig n source target side):=by
  intro i hi j hj u hu v hv e f
  have hj0:j=0:=by change j<1 at hj;omega
  have hv0:v=0:=by change v<1 at hv;omega
  subst j;subst v
  have he:=e.isLt
  have hf:=f.isLt
  change u<n*n at hu
  dsimp [CopyVM.sourceAddress,CopyVM.targetAddress,outputCopyConfig,MultiplyVM.address]
  have hs:2*n*n=2*(n*n):=by ring
  rw [hs] at hbefore
  omega

theorem output_copy_preserves_before (s:MachineState CopyVM.copyProgram)
    (n source target address:ℕ) (side:Fin 2) (ha:address<target):
    (CopyVM.copyAfter s (outputCopyConfig n source target side)).memory address=s.memory address:=by
  apply CopyVM.copyAfter_memory_outside_all
  intro i hi j hj e
  have hj0:j=0:=by change j<1 at hj;omega
  subst j
  rw [outputCopy_targetAddress]
  dsimp [MultiplyVM.address]
  omega

theorem output_normal_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (b n mode qbase tbase base:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hmode:s.naturals 33=mode) (hmode0:mode≠0)
    (hq:s.naturals 34=qbase) (ht:s.naturals 35=tbase) (ho:s.naturals 36=base)
    (hqSep:qbase+2*n*n≤base) (htSep:tbase+2*n*n≤base):
    let out:=runFrom outputProgram A tape s (48*n^2+38)
    OutputContext out b n mode qbase tbase base ∧ out.pc=250 ∧ out.usedBits=s.usedBits ∧
      outputMatrix out.memory base n 0=(fun i j=>MultiplyVM.memoryComplex s.memory qbase n i.val j.val) ∧
      outputMatrix out.memory base n 1=(fun i j=>MultiplyVM.memoryComplex s.memory tbase n i.val j.val):=by
  let p:=outputInitialize s
  have cp:OutputContext p b n mode qbase tbase base:=
    output_initialize_context s b n mode qbase tbase base hs hp hn hmode hq ht ho
  have eInit:=output_initialize_steps A tape s hpc hs
  let q:=outputCopyStart p 0
  have cq:OutputContext q b n mode qbase tbase base:=output_copy_start_context p b n mode qbase tbase base 0 cp
  have eQ:=output_q_start_steps A tape p rfl cp.status (by rw [cp.mode];exact hmode0) cp.zero cp.one cp.two
  have iq:=output_copy_start_inputs p b n mode qbase tbase base 0 cp outputQEmbedding
    (by intro i;change 0+i.val=i.val;omega)
  let u:=runFrom outputProgram A tape q (24*(n*n)+5)
  have hu:=output_copy_call outputQEmbedding (by intro i;change 0+i.val=i.val;omega)
    (fun _ h=>h) A tape q (outputCopyConfig n qbase base 0) rfl iq
  have cu:OutputContext u b n mode qbase tbase base:=output_call_context q u b n mode qbase tbase base cq hu.1
  have upc:u.pc=190:=hu.2.1
  have um:u.memory=(CopyVM.copyAfter (projectState outputQEmbedding.toRegisterEmbedding 0 q)
      (outputCopyConfig n qbase base 0)).memory:=hu.2.2
  have qValue:outputMatrix u.memory base n 0=
      (fun i j=>MultiplyVM.memoryComplex s.memory qbase n i.val j.val):=by
    rw [um,copyAfter_outputMatrix _ n qbase base 0 (output_copy_separated_before n qbase base 0 hqSep)]
    rfl
  have tBefore:∀i j:Fin n,
      MultiplyVM.memoryComplex u.memory tbase n i.val j.val=
        MultiplyVM.memoryComplex s.memory tbase n i.val j.val:=by
    intro i j
    have ha (e:Fin 2):MultiplyVM.address tbase n i.val j.val+e.val<base:=by
      have hflat:=MultiplyVM.flatIndex_lt i.isLt j.isLt
      have he:=e.isLt
      have hs:2*n*n=2*(n*n):=by ring
      rw [hs] at htSep
      dsimp [MultiplyVM.address]
      omega
    have hmem (e:Fin 2):u.memory (MultiplyVM.address tbase n i.val j.val+e.val)=
        s.memory (MultiplyVM.address tbase n i.val j.val+e.val):=by
      rw [um,output_copy_preserves_before _ n qbase base _ 0 (ha e)]
      rfl
    apply Complex.ext
    · exact congrArg realValue (by simpa only [Fin.val_zero,Nat.add_zero] using hmem 0)
    · exact congrArg realValue (by simpa only [Fin.val_one] using hmem 1)
  let r:=outputCopyStart u 1
  have cr:OutputContext r b n mode qbase tbase base:=output_copy_start_context u b n mode qbase tbase base 1 cu
  have eT:=output_t_start_steps A tape u upc cu.status cu.zero cu.one cu.two
  have it:=output_copy_start_inputs u b n mode qbase tbase base 1 cu outputTEmbedding
    (by intro i;change 0+i.val=i.val;omega)
  let v:=runFrom outputProgram A tape r (24*(n*n)+5)
  have hv:=output_copy_call outputTEmbedding (by intro i;change 0+i.val=i.val;omega)
    (fun _ h=>h) A tape r (outputCopyConfig n tbase base 1) rfl it
  have cv:OutputContext v b n mode qbase tbase base:=output_call_context r v b n mode qbase tbase base cr hv.1
  have vpc:v.pc=240:=hv.2.1
  have vm:v.memory=(CopyVM.copyAfter (projectState outputTEmbedding.toRegisterEmbedding 0 r)
      (outputCopyConfig n tbase base 1)).memory:=hv.2.2
  have qFinal:outputMatrix v.memory base n 0=
      (fun i j=>MultiplyVM.memoryComplex s.memory qbase n i.val j.val):=by
    rw [vm,copyAfter_preserves_other_output _ n tbase base 1 0 (by decide)]
    exact qValue
  have tFinal:outputMatrix v.memory base n 1=
      (fun i j=>MultiplyVM.memoryComplex s.memory tbase n i.val j.val):=by
    rw [vm,copyAfter_outputMatrix _ n tbase base 1 (output_copy_separated_before n tbase base 1 htSep)]
    funext i j
    exact tBefore i j
  have eReturn:runFrom outputProgram A tape v 1={v with pc:=250}:=by
    apply output_state_ext
    all_goals simp [runFrom,transition,vpc,cv.status,output_code_240]
  have cost:48*n^2+38=5+(11+((24*(n*n)+5)+(11+((24*(n*n)+5)+1)))):=by ring
  have he:runFrom outputProgram A tape s (48*n^2+38)={v with pc:=250}:=by
    rw [cost,runFrom_add,eInit,runFrom_add,eQ,runFrom_add,runFrom_add,eT,runFrom_add,eReturn]
  rw [he]
  exact ⟨output_context_pc v b n mode qbase tbase base cv 250,rfl,
    hv.1.bits.trans hu.1.bits,qFinal,tFinal⟩

end SchurFormal.OutputAssemblyVM
