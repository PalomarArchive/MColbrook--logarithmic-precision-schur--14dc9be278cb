module
public import Schur.MainProgramLinking
public import Schur.MainProgramBasic
public import Schur.QRSubroutineCall
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule.Circuit
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

private theorem machine_state_ext {P:Program} {s t:MachineState P}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals)
    (hm:s.memory=t.memory) (hp:s.precision=t.precision) (hb:s.usedBits=t.usedBits)
    (hs:s.status=t.status):s=t:=by cases s;cases t;simp_all

@[expose] noncomputable def parameterCallerStart (n kd kp:ℕ):MachineState mainProgram:=
  {SchurFormal.initialState mainProgram n kd kp with pc:=mainEntry 0}

theorem parameter_initial_projection (n kd kp:ℕ):
    projectState mainEmbedding_0.toRegisterEmbedding 0 (parameterCallerStart n kd kp)=
      SchurFormal.initialState parameterEvaluator.program n kd kp:=by
  have hn (r:Fin (parameterEvaluator.program.extraNaturals+3)):
      (mainEmbedding_0.naturals r).val=r.val:=by
    change 0+r.val=r.val
    omega
  apply machine_state_ext
  · rfl
  · funext r;rfl
  · funext r
    simp only [projectState,parameterCallerStart,SchurFormal.initialState,hn]
  · rfl
  · rfl
  · rfl
  · rfl

theorem main_parameter_entry_certificate {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (n kd kp:ℕ) (hv:ControlGrowth.Valid n kd kp):
    ∃steps,steps≤1+parameterPlan.cost (initialTable n kd kp) ∧
      let out:=runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps
      out.pc=(mainBlock 0).labels (mainBlock 0).returnLabel ∧ out.status=.running ∧
      out.precision=none ∧ out.usedBits=0 ∧ (∀r,out.reals r=floatZero) ∧
      out.memory=(fun _=>floatZero) ∧
      (∀i:Fin 441,out.naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩)=
        eval (inputData n kd kp) (table i.val)) ∧
      ∃sourceSteps,steps=1+sourceSteps ∧
        (runFrom parameterEvaluator.program A tape
          (SchurFormal.initialState parameterEvaluator.program n kd kp) sourceSteps).status=.running:=by
  let s:=parameterCallerStart n kd kp
  have ep:runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) 1=s:=
    main_entry_step A tape _ rfl rfl
  obtain ⟨steps,hsteps,result⟩:=parameter_from_initialState n kd kp hv A tape
  have p0:projectState mainEmbedding_0.toRegisterEmbedding 0 s=
      SchurFormal.initialState parameterEvaluator.program n kd kp:=parameter_initial_projection n kd kp
  have hpc:s.pc=mainEmbedding_0.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 0=familyLabelStart mainSources 0+0
    omega
  have hf:=kernel_subroutine_call mainEmbedding_0 parameterEvaluator.returnPC 0
    parameterEvaluator.returnCode (fun _ h=>h) A tape s steps hpc
      (by dsimp only;rw [p0];exact ⟨result.pc,result.status⟩)
  let out:=runFrom mainProgram A tape s steps
  have he:runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) (1+steps)=out:=by
    rw [runFrom_add,ep]
  refine ⟨1+steps,by omega,?_⟩
  rw [he]
  refine ⟨hf.1,hf.2.1,?_,?_,?_,?_,?_,?_⟩
  · rw [hf.2.2.2.1,p0]
    change (runFrom parameterEvaluator.program A tape (SchurFormal.initialState parameterEvaluator.program n kd kp) steps).precision=none
    rw [result.frame.precision]
    rfl
  · rw [hf.2.2.2.2.1,p0]
    change (runFrom parameterEvaluator.program A tape (SchurFormal.initialState parameterEvaluator.program n kd kp) steps).usedBits=0
    rw [result.frame.usedBits]
    rfl
  · intro r
    by_cases inside:∃i,mainEmbedding_0.reals i=r
    · obtain ⟨i,hi⟩:=inside
      rw [←hi,hf.2.2.2.2.2.1 i,p0]
      change (runFrom parameterEvaluator.program A tape (SchurFormal.initialState parameterEvaluator.program n kd kp) steps).reals i=floatZero
      rw [result.frame.reals]
      rfl
    · rw [hf.2.2.2.2.2.2.2.1 r (by intro i hi;exact inside ⟨i,hi⟩)]
      rfl
  · rw [hf.2.2.1,p0]
    change (runFrom parameterEvaluator.program A tape (SchurFormal.initialState parameterEvaluator.program n kd kp) steps).memory=(fun _=>floatZero)
    rw [result.frame.memory]
    rfl
  · intro i
    have hreg:mainEmbedding_0.naturals (tableRegister parameterEvaluator.program 441 parameterEvaluator.tableFits i)=
        mainN ⟨i.val,by have:=i.isLt;omega⟩:=by
      apply Fin.ext
      change 0+i.val=i.val
      omega
    have hvalue:=hf.2.2.2.2.2.2.1 (tableRegister parameterEvaluator.program 441 parameterEvaluator.tableFits i)
    rw [hreg,p0] at hvalue
    exact hvalue.trans (result.values i)
  · exact ⟨steps,rfl,result.status⟩

theorem main_parameter_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (n kd kp:ℕ) (hv:ControlGrowth.Valid n kd kp):
    ∃steps,steps≤1+parameterPlan.cost (initialTable n kd kp) ∧
      let out:=runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps
      out.pc=(mainBlock 0).labels (mainBlock 0).returnLabel ∧ out.status=.running ∧
      out.precision=none ∧ out.usedBits=0 ∧ (∀r,out.reals r=floatZero) ∧
      out.memory=(fun _=>floatZero) ∧
      ∀i:Fin 441,out.naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩)=
        eval (inputData n kd kp) (table i.val):=by
  obtain ⟨steps,hSteps,h⟩:=main_parameter_entry_certificate A tape n kd kp hv
  obtain ⟨pc,status,precision,bits,reals,memory,values,certificate⟩:=h
  exact ⟨steps,hSteps,pc,status,precision,bits,reals,memory,values⟩

end SchurFormal.MainVM
