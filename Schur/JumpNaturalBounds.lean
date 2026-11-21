module
public import Schur.LoopPrefixTools
public import Schur.MatrixMultiplyProgram
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem jump_return_natural_bounds {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState P) (steps M B : ℕ)
    (ret target : Fin (P.extraLabels+1)) (hcode : P.code ret=.jump target)
    (hpc : (runFrom P A tape s steps).pc=ret)
    (hs : (runFrom P A tape s steps).status=.running)
    (hMB : M≤B) (reset : ∀r,(runFrom P A tape s steps).naturals r≤M)
    (through : ∀u,u≤steps → ∀r,(runFrom P A tape s u).naturals r≤B) :
    (∀r,(runFrom P A tape s (steps+1)).naturals r≤M) ∧
    (∀u,u≤steps+1 → ∀r,(runFrom P A tape s u).naturals r≤B) := by
  let middle:=runFrom P A tape s steps
  have finish : runFrom P A tape middle 1={middle with pc:=target} := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hpc,hs,hcode,middle]
  have endpoint : (runFrom P A tape s (steps+1)).naturals=middle.naturals := by
    rw [runFrom_add,finish]
  refine ⟨fun r=>by rw [endpoint];exact reset r,?_⟩
  exact prefix_naturals_append A tape s middle steps 1 B rfl through (fun u hu r=>by
    by_cases hz:u=0
    · subst u;exact (reset r).trans hMB
    · have ho:u=1:=by omega
      subst u
      rw [finish];exact (reset r).trans hMB)

#print axioms jump_return_natural_bounds
end SchurFormal.Operational
