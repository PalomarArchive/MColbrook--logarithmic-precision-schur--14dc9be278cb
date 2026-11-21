module
public import Schur.LocalSplitMultiplyCall
public import Schur.LocalSplitAdjointCall
public import Schur.LinkedMatrixNaturalBounds
public import Schur.LocalSplitNaturalResources
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem split_multiply_natural_bounds {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b left right output M : ℕ)
    (hpc : s.pc=3800) (hs : s.status=.running) (hp : s.precision=some b)
    (hn : s.naturals 0=m) (hl : s.naturals 3=left) (hr : s.naturals 4=right)
    (ho : s.naturals 5=output) (hM : 2 ≤ M) (hNat : ∀r,s.naturals r ≤ M)
    (hRight : right+2*m*m ≤ M) (hOut : output+2*m*m ≤ M) :
    (∀r,(runFrom splitProgram A tape s (24*m^3+13*m^2+4*m+5)).naturals r ≤ M) ∧
    (∀u,u ≤ 24*m^3+13*m^2+4*m+5 → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  have bounds:=linked_matrix_multiply_natural_bounds multiplyEmbedding (fun _ h=>h) A tape s b m left right output M
    hpc hs hp hn hl hr ho hM hNat hRight hOut
  refine ⟨bounds.2,fun u hu r=>(bounds.1 u hu r).trans ?_⟩
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem split_adjoint_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (M : ℕ)
    (hpc : s.pc=5600) (hs : s.status=.running) (hp : s.precision=some b)
    (hn3 : s.naturals 3=p.m) (hn4 : s.naturals 4=rangeU p.work p.m)
    (hn5 : s.naturals 5=p.basis) (hsep : p.basis+2*p.m*p.m ≤ p.work)
    (res : SplitNaturalResources p M) (hNat : ∀r,s.naturals r ≤ M) :
    (∀r,(runFrom splitProgram A tape s (17*(p.m*p.m)+6)).naturals r ≤ M) ∧
    (∀u,u ≤ 17*(p.m*p.m)+6 → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  have room:=res.heap
  dsimp [envelope] at room
  have source : rangeU p.work p.m+2*(p.m*p.m)+1 ≤ M:=by dsimp [rangeU];nlinarith only [room]
  have target : p.basis+2*(p.m*p.m)+1 ≤ M:=by nlinarith only [room,hsep]
  have bounds:=linked_adjoint_natural_bounds adjointEmbedding (fun _ h=>h) A tape s b p.m (rangeU p.work p.m) p.basis M
    hpc hs hp hn3 hn4 hn5 res.two hNat source target
  refine ⟨bounds.2,fun u hu r=>(bounds.1 u hu r).trans ?_⟩
  exact Nat.pow_le_pow_right (by omega) (by decide)

end SchurFormal.LocalSplitVM
