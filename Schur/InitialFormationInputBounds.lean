module
public import Schur.InitialFormationSetupBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem formation_input_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b input M : ℕ)
    (hpc : s.pc=100) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*n*n) (hi : s.naturals 4=input)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hEnd : input+2*n*n≤M) :
    (∀t,t≤10*n*n+3 → ∀r,(runFrom formationProgram A tape s t).naturals r≤M^(2^16)) ∧
      ∀r,(runFrom formationProgram A tape s (10*n*n+3)).naturals r≤M := by
  let e:=formationInputEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  have sourceNat : ∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have cost : 10*n*n+3=5*(2*n*n)+3:=by ring
  have execution : runFrom InputMatrixVM.inputProgram A tape src (10*n*n+3)=
      InputMatrixVM.inputAfter b A src (2*n*n) input:=by
    rw [cost]
    exact InputMatrixVM.input_steps A tape src b (2*n*n) input rfl hs hp hc hi
  have status : (runFrom InputMatrixVM.inputProgram A tape src (10*n*n+3)).status=.running:=by
    rw [execution,(InputMatrixVM.inputAfter_frame b A src (2*n*n) input).2.2.2]
    exact hs
  have reset : ∀r,(runFrom InputMatrixVM.inputProgram A tape src (10*n*n+3)).naturals r≤M:=by
    rw [execution]
    change ∀r,(InputMatrixVM.loopAfter b A (InputMatrixVM.setupAfter src) input 0 (2*n*n)).naturals r≤M
    exact InputMatrixVM.loopAfter_naturals b A (InputMatrixVM.setupAfter src) (2*n*n) input 0 (2*n*n) M
      (InputMatrixVM.setupAfter_naturals src M hM sourceNat) (by omega) hEnd
  have through : ∀t,t≤10*n*n+3 → ∀r,(runFrom InputMatrixVM.inputProgram A tape src t).naturals r≤M^(2^16):=by
    intro t ht r
    have bound:=InputMatrixVM.input_prefix_naturals A tape src b (2*n*n) input M rfl hs hp hc hi hM sourceNat hEnd
      t (by rw [←cost];exact ht) r
    exact bound.trans (Nat.pow_le_pow_right (by omega) (by decide))
  constructor
  · apply subroutine_prefix_naturals_bound e 10 4 rfl (fun _ h=>h) A tape s (10*n*n+3)
      (M^(2^16)) hpc status
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact through
  · exact subroutine_return_naturals_bound e 10 4 rfl (fun _ h=>h) A tape s (10*n*n+3)
      M hpc status hNat reset

end SchurFormal.InitialFormationVM
