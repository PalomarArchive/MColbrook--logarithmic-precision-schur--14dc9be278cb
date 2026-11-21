module
public import Schur.BFSInitializationLayout
public import Schur.SubroutineFrame
public section
namespace SchurFormal.BFSInitializationVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

theorem initialization_fill_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState initializationProgram) (count base : ℕ)
    (hpc : s.pc=20) (hs : s.status=.running)
    (hc : s.naturals 19=count) (hb : s.naturals 20=base) :
    StateRelation initializationFillEmbedding.toRegisterEmbedding
      (FillVM.fillAfter (projectState initializationFillEmbedding.toRegisterEmbedding 0 s) count base)
      (runFrom initializationProgram A tape s (4*count+3)) ∧
      (∀r : Fin (initializationProgram.extraNaturals+3),r.val<16 →
        (runFrom initializationProgram A tape s (4*count+3)).naturals r=s.naturals r) := by
  let e := initializationFillEmbedding
  let u := projectState e.toRegisterEmbedding 0 s
  have hSourceCount : u.naturals 3=count := hc
  have hSourceBase : u.naturals 4=base := hb
  have hRun := FillVM.fill_steps A tape u count base rfl hs hSourceCount hSourceBase
  have hPrefix := FillVM.fill_prefix_avoids_return A tape u count base rfl hs hSourceCount hSourceBase
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation e.toRegisterEmbedding 0 s hpc
  have href := runFrom_subroutine e A tape u s hrel (4*count+3) (fun j hj _ => hPrefix j hj)
  rw [hRun] at href
  refine ⟨href,?_⟩
  intro r hr
  exact subroutine_natural_frame e A tape u s hrel (4*count+3) (fun j hj => hPrefix j hj) r (by
    intro i heq
    have hv := congrArg Fin.val heq
    change 16+i.val=r.val at hv
    omega)

theorem initialization_copy_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState initializationProgram) (c : CopyVM.Config)
    (hpc : s.pc=40)
    (hInputs : CopyVM.Inputs (projectState initializationCopyEmbedding.toRegisterEmbedding 0 s) c) :
    StateRelation initializationCopyEmbedding.toRegisterEmbedding
      (CopyVM.copyAfter (projectState initializationCopyEmbedding.toRegisterEmbedding 0 s) c)
      (runFrom initializationProgram A tape s ((20*c.cols+4)*c.rows+5)) ∧
      (∀r : Fin (initializationProgram.extraNaturals+3),r.val<16 →
        (runFrom initializationProgram A tape s ((20*c.cols+4)*c.rows+5)).naturals r=s.naturals r) := by
  let e := initializationCopyEmbedding
  let u := projectState e.toRegisterEmbedding 0 s
  have hRun := CopyVM.copy_steps A tape u c hInputs rfl
  have hPrefix := CopyVM.copy_prefix_avoids_return A tape u c hInputs rfl
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation e.toRegisterEmbedding 0 s hpc
  have href := runFrom_subroutine e A tape u s hrel ((20*c.cols+4)*c.rows+5) (fun j hj _ => hPrefix j hj)
  rw [hRun] at href
  refine ⟨href,?_⟩
  intro r hr
  exact subroutine_natural_frame e A tape u s hrel ((20*c.cols+4)*c.rows+5) (fun j hj => hPrefix j hj) r (by
    intro i heq
    have hv := congrArg Fin.val heq
    change 16+i.val=r.val at hv
    omega)
end SchurFormal.BFSInitializationVM
