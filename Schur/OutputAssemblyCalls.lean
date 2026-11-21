module
public import Schur.OutputAssemblyPhases
public import Schur.QRSubroutineCall
public section
namespace SchurFormal.OutputAssemblyVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

structure OutputCallFrame (s t:MachineState outputProgram):Prop where
  status:t.status=.running
  precision:t.precision=s.precision
  bits:t.usedBits=s.usedBits
  naturals:∀r,32≤r.val → t.naturals r=s.naturals r

theorem output_call_context (s t:MachineState outputProgram) (b n mode qbase tbase outbase:ℕ)
    (h:OutputContext s b n mode qbase tbase outbase) (frame:OutputCallFrame s t):
    OutputContext t b n mode qbase tbase outbase:=
  ⟨frame.status,frame.precision.trans h.precision,
    (frame.naturals 32 (by decide)).trans h.order,(frame.naturals 33 (by decide)).trans h.mode,
    (frame.naturals 34 (by decide)).trans h.qbase,(frame.naturals 35 (by decide)).trans h.tbase,
    (frame.naturals 36 (by decide)).trans h.outbase,(frame.naturals 40 (by decide)).trans h.zero,
    (frame.naturals 41 (by decide)).trans h.one,(frame.naturals 42 (by decide)).trans h.two,
    (frame.naturals 43 (by decide)).trans h.four,(frame.naturals 44 (by decide)).trans h.entries⟩

theorem output_call_transfer {P:Program}
    (e:SubroutineEmbedding P outputProgram) (hN:P.extraNaturals+3≤32)
    (hn:∀i,(e.naturals i).val=i.val)
    (ret:Fin (P.extraLabels+1)) (base:Fin (P.extraNaturals+3))
    (hhalt:P.code ret=.halt base) (ha:∀pc,pc≠ret → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (steps:ℕ) (hpc:s.pc=e.labels 0)
    (hfinish:
      let u:=projectState e.toRegisterEmbedding 0 s
      let v:=runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision ∧ v.usedBits=u.usedBits):
    let src:=runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps
    let dst:=runFrom outputProgram A tape s steps
    OutputCallFrame s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory:=by
  have hf:=kernel_subroutine_call e ret base hhalt ha A tape s steps hpc ⟨hfinish.1,hfinish.2.1⟩
  dsimp only at hf ⊢
  have outside (r:Fin 64) (hr:32≤r.val):∀i,e.naturals i≠r:=by
    intro i he
    have hv:=congrArg Fin.val he
    rw [hn] at hv
    have hi:=i.isLt
    omega
  exact ⟨⟨hf.2.1,hf.2.2.2.1.trans hfinish.2.2.1,hf.2.2.2.2.1.trans hfinish.2.2.2,
    fun r hr=>hf.2.2.2.2.2.2.2.2 r (outside r hr)⟩,hf.1,hf.2.2.1⟩

theorem output_fill_call {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (count base:ℕ)
    (hpc:s.pc=100) (hs:s.status=.running) (hc:s.naturals 3=count) (hb:s.naturals 4=base):
    let t:=runFrom outputProgram A tape s (4*count+3)
    OutputCallFrame s t ∧ t.pc=110 ∧
      ∀a,t.memory a=if base≤a ∧ a<base+count then s.reals 0 else s.memory a:=by
  let e:=outputZeroEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  have he:=FillVM.fill_steps A tape src count base rfl hs hc hb
  have hm:=FillVM.fillAfter_frame src count base
  have hf:=output_call_transfer e (by decide) (by intro i;change 0+i.val=i.val;omega)
    10 4 rfl (fun _ h=>h) A tape s (4*count+3) hpc
    (by dsimp only;rw [he];exact ⟨hm.1,hm.2.2.2.trans hs,hm.2.1,hm.2.2.1⟩)
  exact ⟨hf.1,hf.2.1,fun a=>by
    rw [hf.2.2,FillVM.fill_program_memory A tape src count base rfl hs hc hb a]
    rfl⟩

theorem output_diagonal_call {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (count base stride:ℕ)
    (hpc:s.pc=120) (hs:s.status=.running)
    (hc:s.naturals 3=count) (hb:s.naturals 4=base) (hstride:s.naturals 5=stride):
    let t:=runFrom outputProgram A tape s (5*count+3)
    OutputCallFrame s t ∧ t.pc=130 ∧
      ∀a,t.memory a=if ∃i,i<count ∧ a=base+stride*i then s.reals 0 else s.memory a:=by
  let e:=outputDiagonalEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  have he:=StridedFillVM.fill_steps A tape src count base stride rfl hs hc hb hstride
  have hm:=StridedFillVM.fillAfter_frame src count base stride
  have hf:=output_call_transfer e (by decide) (by intro i;change 0+i.val=i.val;omega)
    10 4 rfl (fun _ h=>h) A tape s (5*count+3) hpc
    (by dsimp only;rw [he];exact ⟨hm.1,hm.2.2.2.trans hs,hm.2.1,hm.2.2.1⟩)
  exact ⟨hf.1,hf.2.1,fun a=>by
    rw [hf.2.2,StridedFillVM.fill_program_memory A tape src count base stride rfl hs hc hb hstride a]
    rfl⟩

theorem output_copy_call
    (e:SubroutineEmbedding CopyVM.copyProgram outputProgram)
    (hn:∀i,(e.naturals i).val=i.val) (ha:∀pc,pc≠40 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (c:CopyVM.Config)
    (hpc:s.pc=e.labels 0) (hi:CopyVM.Inputs (projectState e.toRegisterEmbedding 0 s) c):
    let t:=runFrom outputProgram A tape s ((20*c.cols+4)*c.rows+5)
    OutputCallFrame s t ∧ t.pc=e.labels 40 ∧
      t.memory=(CopyVM.copyAfter (projectState e.toRegisterEmbedding 0 s) c).memory:=by
  let src:=projectState e.toRegisterEmbedding 0 s
  have he:=CopyVM.copy_steps A tape src c hi rfl
  have hm:=CopyVM.copyAfter_frame src c
  have hf:=output_call_transfer e (by decide) hn 40 6 rfl ha A tape s _ hpc
    (by dsimp only;rw [he];exact ⟨hm.1,hm.2.2.2.trans hi.status,hm.2.1,hm.2.2.1⟩)
  exact ⟨hf.1,hf.2.1,hf.2.2.trans (congrArg MachineState.memory he)⟩

end SchurFormal.OutputAssemblyVM
