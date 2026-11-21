module
public import Schur.MatrixMultiplyNaturalBounds
public import Schur.AdjointBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem linked_matrix_multiply_natural_bounds {Q : Program}
    (e : SubroutineEmbedding MultiplyVM.multiplyProgram Q)
    (hactive : ∀pc,pc≠80 → e.active pc)
    {inputOrder cap : ℕ} (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (b m a c out M : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals (e.naturals 0)=m) (ha : s.naturals (e.naturals 3)=a)
    (hc : s.naturals (e.naturals 4)=c) (ho : s.naturals (e.naturals 5)=out)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hRight : c+2*m*m≤M) (hOut : out+2*m*m≤M) :
    (∀t,t≤24*m^3+13*m^2+4*m+5 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^24)) ∧
      ∀r,(runFrom Q A tape s (24*m^3+13*m^2+4*m+5)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have ns : ∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have bounds:=MultiplyVM.matrix_entry_natural_bounds A tape b m a c out M src rfl hs hp hm ha hc ho hM ns hRight hOut
  have execution:=MultiplyVM.matrix_return_steps A tape b m a c out src rfl hs hp hm ha hc ho
  have status : (runFrom MultiplyVM.multiplyProgram A tape src (24*m^3+13*m^2+4*m+5)).status=.running:=by
    rw [execution]
    exact MultiplyVM.matrixReturn_running b m a c out src hs hp hm ha hc ho
  constructor
  · exact subroutine_prefix_naturals_bound e 80 5 rfl hactive A tape s _ _ hpc status
      (fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)) bounds.2
  · exact subroutine_return_naturals_bound e 80 5 rfl hactive A tape s _ M hpc status hNat bounds.1

theorem linked_adjoint_natural_bounds {Q : Program}
    (e : SubroutineEmbedding AdjointVM.adjointProgram Q)
    (hactive : ∀pc,pc≠40 → e.active pc)
    {inputOrder cap : ℕ} (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (b m source target M : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals (e.naturals 3)=m) (hsrc : s.naturals (e.naturals 4)=source)
    (hout : s.naturals (e.naturals 5)=target)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hSource : source+2*(m*m)+1≤M) (hTarget : target+2*(m*m)+1≤M) :
    (∀t,t≤17*(m*m)+6 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^17)) ∧
      ∀r,(runFrom Q A tape s (17*(m*m)+6)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have ns : ∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have bounds:=AdjointVM.adjoint_entry_natural_bounds A tape src b m source target M rfl hs hp hm hsrc hout hM ns hSource hTarget
  have returned:=AdjointVM.adjoint_entry_active A tape src b m source target rfl hs hp hm hsrc hout
  constructor
  · exact subroutine_prefix_naturals_bound e 40 5 rfl hactive A tape s _ _ hpc returned.2.1
      (fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)) bounds.2
  · exact subroutine_return_naturals_bound e 40 5 rfl hactive A tape s _ M hpc returned.2.1 hNat bounds.1

end SchurFormal.Operational
