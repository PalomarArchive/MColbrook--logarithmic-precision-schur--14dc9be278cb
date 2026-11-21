module
public import Schur.NativeCircuitCompilerCore

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem tableEvaluator_subroutine_call {B : ℕ} (hB : 3 ≤ B)
    {transform : (Fin B → ℕ) → Fin B → ℕ}
    {safe : (Fin B → ℕ) → Prop} {bound : (Fin B → ℕ) → ℕ}
    (ev : TableEvaluator B transform safe bound) {Q : Program}
    (hBQ : B ≤ Q.extraNaturals+3) (e : SubroutineEmbedding ev.program Q)
    (hactive : ∀pc,pc ≠ ev.returnPC → e.active pc)
    (hshared : ∀i,e.naturals (tableRegister ev.program B ev.tableFits i)=
      tableRegister Q B hBQ i)
    (values : Fin B → ℕ) (hSafe : safe values) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (hpc : s.pc=e.labels 0) (hs : s.status=.running)
    (hvalues : ∀i,s.naturals (tableRegister Q B hBQ i)=values i) :
    ∃steps,steps ≤ bound values ∧
      TableResult B hBQ (e.labels ev.returnPC) s (runFrom Q A tape s steps) (transform values) ∧
      ∀r,(∀i,e.naturals i ≠ r) →
        (runFrom Q A tape s steps).naturals r=s.naturals r := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hsrcValues : ∀i,src.naturals (tableRegister ev.program B ev.tableFits i)=values i := by
    intro i
    change s.naturals (e.naturals (tableRegister ev.program B ev.tableFits i))=values i
    rw [hshared]
    exact hvalues i
  obtain ⟨steps,hsteps,hsrc⟩:=ev.correct values hSafe A tape src rfl hs hsrcValues
  have hcall:=scalar_subroutine_call e ev.returnPC 0 ev.returnCode hactive ev.scalar A tape s
    steps hpc ⟨hsrc.pc,hsrc.status⟩
  dsimp only at hcall
  rcases hcall with ⟨hpcDst,hsDst,hmem,hprec,hbits,hreals,hnats,hRframe,hNframe⟩
  refine ⟨steps,hsteps,⟨hpcDst,hsDst,?_,?_⟩,hNframe⟩
  · intro i
    rw [←hshared]
    exact (hnats (tableRegister ev.program B ev.tableFits i)).trans (hsrc.values i)
  · constructor
    · funext r
      by_cases hr:∃i,e.reals i=r
      · obtain ⟨i,rfl⟩:=hr
        exact (hreals i).trans (congrFun hsrc.frame.reals i)
      · exact hRframe r (by intro i hi;exact hr ⟨i,hi⟩)
    · exact hmem
    · exact hprec
    · exact hbits
    · intro i
      have hi : e.naturals (inputRegister ev.program i)=inputRegister Q i :=
        hshared ⟨i.val,by omega⟩
      rw [←hi]
      exact (hnats (inputRegister ev.program i)).trans (hsrc.frame.inputs i)

#print axioms tableEvaluator_subroutine_call
end SchurFormal.NativeControl.Compiler
