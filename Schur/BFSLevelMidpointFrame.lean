module
public import Schur.BFSLevelMidpointCall
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem level_midpoint_frame {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (b : ℕ) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 380 (by decide)) (hs : s.status=.running)
    (hb : s.precision=some b) (hh : s.naturals 35=if horizontal then 1 else 0)
    (h2 : realValue (s.reals 4)=2) :
    let f := runFrom (levelProgram k) A tape s 4
    f.pc=controlLabel k 386 (by decide) ∧ f.status=.running ∧
      f.memory=s.memory ∧ f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 37≤r.val →
        f.naturals r=s.naturals r) ∧
      (∀r : Fin (levelProgram k).realRegisters,r≠5 → f.reals r=s.reals r) ∧
      f.reals 5=(CellMidpointVM.midpointAfter
        (projectState (midpointEmbedding k).toRegisterEmbedding 0 s) b horizontal).reals 5 := by
  dsimp only
  let e := midpointEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  have hsource := CellMidpointVM.midpoint_steps A tape u b horizontal rfl hs hb hh h2
  have hpref := CellMidpointVM.midpoint_prefix_avoids_return A tape u b horizontal rfl hs hb hh h2
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have href := runFrom_subroutine e A tape u s hrel 4 (fun j hj _=>hpref j hj)
  rw [hsource] at href
  rcases href with ⟨hPC,hReal,hNat,hMemory,hPrecision,hBits,hStatus⟩
  refine ⟨hPC,hStatus.trans hs,hMemory,hPrecision,hBits,?_,?_,hReal 5⟩
  · intro r hr
    exact subroutine_natural_frame e A tape u s hrel 4 (fun j hj=>hpref j hj) r (by
      intro i heq
      have hv := congrArg Fin.val heq
      change 32+i.val=r.val at hv
      have hi : i.val<5 := i.isLt
      rcases hr with hr|hr <;> omega)
  · intro r hr
    by_cases hmem : ∃i,e.reals i=r
    · obtain ⟨i,rfl⟩ := hmem
      have hi : i≠5 := by
        intro hi
        subst i
        exact hr rfl
      have hunchanged : (CellMidpointVM.midpointAfter u b horizontal).reals i=u.reals i := by
        simp [CellMidpointVM.midpointAfter,Function.update_apply,hi]
      have hu : u.reals i=s.reals (e.reals i) := rfl
      exact (hReal i).trans (hunchanged.trans hu)
    · exact subroutine_real_frame e A tape u s hrel 4 (fun j hj=>hpref j hj) r
        (by intro i heq; exact hmem ⟨i,heq⟩)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
