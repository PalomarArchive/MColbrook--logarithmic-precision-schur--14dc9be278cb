module
public import Schur.LocalSplitRankControl
public import Schur.LocalSplitNaturalResources
public import Schur.LocalSplitAllPathsFrame
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem split_projector_rank_natural_reset {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (hpc:s.pc=3092) (hs:s.status=.running)
    (hz:s.naturals 157=0) (hf:s.naturals 9=0) (M:ℕ) (hNat:∀r,s.naturals r≤M) :
    ∀r,(runFrom splitProgram A tape s 4).naturals r≤M := by
  intro r
  simp [runFrom,transition,hpc,hs,hz,hf,scanP_return,naturalOperation,Function.update_apply]
  split_ifs <;> exact hNat _

theorem split_rank_commit_natural_reset {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (hpc:s.pc=3174) (hs:s.status=.running)
    (hz:s.naturals 157=0) (hf:s.naturals 8=0) (M:ℕ) (hNat:∀r,s.naturals r≤M) :
    ∀r,(runFrom splitProgram A tape s 3).naturals r≤M := by
  intro r
  simp [runFrom,transition,hpc,hs,hz,hf,rank_return,naturalOperation,Function.update_apply]
  split_ifs <;> exact hNat _

theorem split_rejected_natural_reset (s:MachineState splitProgram) (M:ℕ)
    (hM:1≤M) (hNat:∀r,s.naturals r≤M) : ∀r,(splitRejected s).naturals r≤M := by
  intro r
  simp only [splitRejected,Function.update_apply]
  split_ifs <;> first | exact hM | exact hNat _

#print axioms split_projector_rank_natural_reset
#print axioms split_rank_commit_natural_reset
#print axioms split_rejected_natural_reset
end SchurFormal.LocalSplitVM
