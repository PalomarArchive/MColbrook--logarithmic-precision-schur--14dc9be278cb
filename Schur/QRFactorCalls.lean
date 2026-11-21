module
public import Schur.QRFactorLinking
public import Schur.QRCopyFrame
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.CopyVM SchurFormal.FillVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance factorCallsLinked_reals :
    NeZero (linkedProgram factorShape factorConstants factorFallback factorBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩

structure FactorCallFrame (s t : MachineState factorProgram) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  usedBits : t.usedBits=s.usedBits
  naturals : ∀ r,48≤r.val → t.naturals r=s.naturals r

theorem factor_call_transfer {P : Program}
    (e : SubroutineEmbedding P factorProgram) (hN : P.extraNaturals+3≤48)
    (hn : ∀ i,(e.naturals i).val=i.val)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (ha : ∀ pc,pc≠ret → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u := projectState e.toRegisterEmbedding 0 s
      let v := runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision ∧ v.usedBits=u.usedBits) :
    let u := projectState e.toRegisterEmbedding 0 s
    let src := runFrom P A tape u steps
    let dst := runFrom factorProgram A tape s steps
    FactorCallFrame s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧
      (∀ i,dst.reals (e.reals i)=src.reals i) ∧
      (∀ i,dst.naturals (e.naturals i)=src.naturals i) := by
  have hf := kernel_subroutine_call e ret base hhalt ha A tape s steps hpc
    ⟨hfinish.1,hfinish.2.1⟩
  dsimp only at hf ⊢
  have hno (r : Fin 64) (h48 : 48≤r.val) : ∀ i,e.naturals i≠r := by
    intro i he
    have hv := congrArg Fin.val he
    rw [hn i] at hv
    have hi := i.isLt
    omega
  exact ⟨⟨hf.2.1,hf.2.2.2.1.trans hfinish.2.2.1,
    hf.2.2.2.2.1.trans hfinish.2.2.2,
    fun r h48 => hf.2.2.2.2.2.2.2.2 r (hno r h48)⟩,
    hf.1,hf.2.2.1,hf.2.2.2.2.2.1,hf.2.2.2.2.2.2.1⟩

theorem factor_copy_call
    (e : SubroutineEmbedding copyProgram factorProgram)
    (hn : ∀ i,(e.naturals i).val=i.val)
    (ha : ∀ pc,pc≠40 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (c : Config)
    (hpc : s.pc=e.labels 0) (hinput : Inputs (projectState e.toRegisterEmbedding 0 s) c)
    (hsep : Separated c) (hstride : c.targetCol+c.cols≤c.targetStride) :
    let q := runFrom factorProgram A tape s ((20*c.cols+4)*c.rows+5)
    FactorCallFrame s q ∧ q.pc=e.labels 40 ∧
      (∀ i : Fin c.rows,∀ j : Fin c.cols,
        SchurFormal.MultiplyVM.memoryComplex q.memory c.target c.targetStride
          (c.targetRow+i.val) (c.targetCol+j.val)=
        SchurFormal.MultiplyVM.memoryComplex s.memory c.source c.sourceStride
          (c.sourceRow+i.val) (c.sourceCol+j.val)) ∧
      ∀ a,CopyOutside c a → q.memory a=s.memory a := by
  let u := projectState e.toRegisterEmbedding 0 s
  have he := copy_steps A tape u c hinput rfl
  have hm := copyAfter_frame u c
  have hf := factor_call_transfer e (by decide) hn 40 6 rfl ha A tape s
    ((20*c.cols+4)*c.rows+5) hpc
    (by dsimp only;rw [he];exact ⟨hm.1,hm.2.2.2.trans hinput.status,hm.2.1,hm.2.2.1⟩)
  exact ⟨hf.1,hf.2.1,
    fun i j => by rw [hf.2.2.1];exact copy_program_matrix A tape u c hinput rfl hsep hstride i j,
    fun a ha => by rw [hf.2.2.1];exact copy_program_memory_outside A tape u c hinput rfl a ha⟩

theorem factor_fill_call
    (e : SubroutineEmbedding fillProgram factorProgram)
    (hn : ∀ i,(e.naturals i).val=i.val)
    (ha : ∀ pc,pc≠10 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (count base : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running)
    (h3 : (projectState e.toRegisterEmbedding 0 s).naturals 3=count)
    (h4 : (projectState e.toRegisterEmbedding 0 s).naturals 4=base) :
    let q := runFrom factorProgram A tape s (4*count+3)
    FactorCallFrame s q ∧ q.pc=e.labels 10 ∧
      ∀ a,q.memory a=if base≤a ∧ a<base+count then s.reals (e.reals 0) else s.memory a := by
  let u := projectState e.toRegisterEmbedding 0 s
  have he := fill_steps A tape u count base rfl hs h3 h4
  have hm := fillAfter_frame u count base
  have hf := factor_call_transfer e (by decide) hn 10 4 rfl ha A tape s
    (4*count+3) hpc
    (by dsimp only;rw [he];exact ⟨hm.1,hm.2.2.2.trans hs,hm.2.1,hm.2.2.1⟩)
  exact ⟨hf.1,hf.2.1,fun a => by
    rw [hf.2.2.1,fill_program_memory A tape u count base rfl hs h3 h4 a]
    rfl⟩

end SchurFormal.QRFactorVM
