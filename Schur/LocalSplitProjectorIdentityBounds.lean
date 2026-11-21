module
public import Schur.LocalSplitProjectorIdentity
public import Schur.LocalSplitProjectorControlBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem projector_identity_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (b:ℕ) (p:SplitData) (used M:ℕ)
    (ctx:SplitThresholdContext s b p used) (hpc:s.pc=2899) (hflag:s.naturals 108=0)
    (res:SplitNaturalResources p M) (hNat:∀r,s.naturals r≤M) :
    (∀r,(runFrom splitProgram A tape s (8*p.m*p.m+5*p.m+23)).naturals r≤M) ∧
      ∀u,u≤8*p.m*p.m+5*p.m+23→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^64) := by
  let u:=projectorFillStart s b
  have eu:=projector_fill_start_steps A tape s b hpc ctx.status ctx.precision hflag ctx.zero
  have fu:=(projector_fixed_frames s b ctx.status).1
  have cu:=split_threshold_context_call s u b p used ctx fu
  have uNat:=(projector_fixed_natural_resets s b p used M ctx.toSplitContext res hNat).1
  let TF:=4*(2*p.m*p.m)+3
  let z:=runFrom splitProgram A tape u TF
  have fill:=projector_fill_call A tape u b (2*p.m*p.m) (inverseR p.work p.m) rfl cu.status cu.precision
    (by simp [u,projectorFillStart,ctx.entries]) (by simp [u,projectorFillStart,ctx.inverseR])
  have fillB:=projector_fill_natural_bounds A tape u (2*p.m*p.m) (inverseR p.work p.m) M rfl cu.status
    (by simp [u,projectorFillStart,ctx.entries]) (by simp [u,projectorFillStart,ctx.inverseR])
    res.two uNat (by have room:=res.heap;dsimp [inverseR,envelope] at *;nlinarith)
  have cz:=split_threshold_context_call u z b p used cu fill.1
  let v:=projectorDiagonalStart z b
  have ev:=projector_diagonal_start_steps A tape z b fill.2.1 cz.status cz.precision cz.zero cz.one cz.two
  have fv:=(projector_fixed_frames z b cz.status).2.1
  have cv:=split_threshold_context_call z v b p used cz fv
  have vNat:=(projector_fixed_natural_resets z b p used M cz.toSplitContext res fillB.2).2.1
  let TD:=5*p.m+3
  let d:=runFrom splitProgram A tape v TD
  have diag:=projector_diagonal_call A tape v b p.m (inverseR p.work p.m) rfl cv.status cv.precision
    (by simp [v,projectorDiagonalStart,cz.order]) (by simp [v,projectorDiagonalStart,cz.inverseR])
    (by simp [v,projectorDiagonalStart,cz.order])
  have diagB:=projector_diagonal_natural_bounds A tape v p.m (inverseR p.work p.m) M rfl cv.status
    (by simp [v,projectorDiagonalStart,cz.order]) (by simp [v,projectorDiagonalStart,cz.inverseR])
    (by simp [v,projectorDiagonalStart,cz.order]) res.two vNat
    (by have room:=res.heap;dsimp [inverseR,envelope] at *;nlinarith)
  have cd:=split_threshold_context_call v d b p used cv diag.1
  let r:=projectorSubtractStart d
  have er:=projector_subtract_start_steps A tape d diag.2.1 cd.status cd.zero
  have rNat:=(projector_fixed_natural_resets d b p used M cd.toSplitContext res diagB.2).2.2.1
  have toZ:runFrom splitProgram A tape s (5+TF)=z:=by rw [Operational.runFrom_add,eu]
  have toV:runFrom splitProgram A tape s (5+TF+6)=v:=by rw [Operational.runFrom_add,toZ,ev]
  have toD:runFrom splitProgram A tape s (5+TF+6+TD)=d:=by rw [Operational.runFrom_add,toV]
  have toR:runFrom splitProgram A tape s (5+TF+6+TD+6)=r:=by rw [Operational.runFrom_add,toD,er]
  have zB:=prefix_naturals_append A tape s u 5 TF (M^(2^64)) eu
    (split_fixed_prefix A tape s M 5 res.literals hNat (by decide))
    (fun t ht j=>(fillB.1 t ht j).trans (Nat.pow_le_pow_right (by have h:=res.two;omega) (by decide)))
  have vB:=prefix_naturals_append A tape s z (5+TF) 6 (M^(2^64)) toZ zB
    (split_fixed_prefix A tape z M 6 res.literals fillB.2 (by decide))
  have dB:=prefix_naturals_append A tape s v (5+TF+6) TD (M^(2^64)) toV vB
    (fun t ht j=>(diagB.1 t ht j).trans (Nat.pow_le_pow_right (by have h:=res.two;omega) (by decide)))
  have rB:=prefix_naturals_append A tape s d (5+TF+6+TD) 6 (M^(2^64)) toD dB
    (split_fixed_prefix A tape d M 6 res.literals diagB.2 (by decide))
  have length:5+TF+6+TD+6=8*p.m*p.m+5*p.m+23:=by dsimp [TF,TD];ring
  rw [length] at toR rB
  exact ⟨by rw [toR];exact rNat,rB⟩

#print axioms projector_identity_natural_bounds
end SchurFormal.LocalSplitVM
