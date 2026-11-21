module
public import Schur.LocalSplitProjectorControl
public import Schur.LocalSplitNaturalResources
public import Schur.StructuralCallBounds
public import Schur.StructuralLoopCallBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem projector_fixed_natural_resets (s:MachineState splitProgram) (b:ℕ) (p:SplitData) (used M:ℕ)
    (ctx:SplitContext s b p used) (res:SplitNaturalResources p M) (hNat:∀r,s.naturals r≤M) :
    (∀r,(projectorFillStart s b).naturals r≤M) ∧
    (∀r,(projectorDiagonalStart s b).naturals r≤M) ∧
    (∀r,(projectorSubtractStart s).naturals r≤M) ∧
    (∀r,(projectorHalfStart s b).naturals r≤M) ∧
    (∀r,(projectorScanStart s).naturals r≤M) := by
  have mBound : p.m≤M:=by rw [←ctx.order];exact hNat 128
  have strideBound : 2*(p.m+1)≤M:=by
    have room:=res.heap;dsimp [envelope] at room;nlinarith
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro r
  all_goals simp only [projectorFillStart,projectorDiagonalStart,projectorSubtractStart,projectorHalfStart,
    projectorScanStart,Function.update_apply,ctx.order]
  all_goals split_ifs <;> first | exact hNat _ | exact mBound | exact strideBound | omega

theorem projector_fill_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (count base M:ℕ)
    (hpc:s.pc=3000) (hs:s.status=.running) (hc:s.naturals 3=count) (hb:s.naturals 4=base)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hEnd:base+count≤M) :
    (∀u,u≤4*count+3→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^4)) ∧
      ∀r,(runFrom splitProgram A tape s (4*count+3)).naturals r≤M :=
  linked_fill_natural_bounds fillIEmbedding (fun _ h=>h) A tape s count base M hpc hs hc hb hM hNat hEnd

theorem projector_diagonal_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (m base M:ℕ)
    (hpc:s.pc=3020) (hs:s.status=.running) (hc:s.naturals 3=m) (hb:s.naturals 4=base)
    (hStride:s.naturals 5=2*(m+1)) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hEnd:base+2*(m+1)*m≤M) :
    (∀u,u≤5*m+3→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^5)) ∧
      ∀r,(runFrom splitProgram A tape s (5*m+3)).naturals r≤M :=
  linked_strided_fill_natural_bounds diagonalIEmbedding (fun _ h=>h) A tape s m base (2*(m+1)) M
    hpc hs hc hb hStride hM hNat hEnd

#print axioms projector_fixed_natural_resets
#print axioms projector_fill_natural_bounds
#print axioms projector_diagonal_natural_bounds
end SchurFormal.LocalSplitVM
