module
public import Schur.InitialFormationInputBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem formation_prepare_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b input M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hn : s.naturals 128=n) (hi : s.naturals 129=input)
    (hM : 2≤M) (literal : NativeLiteralBound formationProgram M)
    (hNat : ∀r,s.naturals r≤M) (hEnd : input+2*n*n≤M) :
    (∀t,t≤10*n*n+22 → ∀r,(runFrom formationProgram A tape s t).naturals r≤M^(2^16)) ∧
      ∀r,(runFrom formationProgram A tape s (10*n*n+22)).naturals r≤M := by
  let p:=formationInitialize s
  have ep : runFrom formationProgram A tape s 9=p:=formation_initialize_steps A tape s hpc hs
  have pNat : ∀r,p.naturals r≤M:=formation_initialize_natural_reset s n M hn hM hNat (by omega)
  have p3 : p.naturals 3=2*n*n:=by simp [p,formationInitialize,hn,Nat.mul_comm,Nat.mul_assoc]
  have p4 : p.naturals 4=input:=by simp [p,formationInitialize,hi]
  let q:=runFrom formationProgram A tape p (10*n*n+3)
  have call:=formation_input_call A tape p b input rfl hs hp p3 p4
  have qNat:=formation_input_natural_bounds A tape p b input M rfl hs hp p3 p4 hM pNat hEnd
  have zero : q.naturals 140=0:=by
    have kept : q.naturals 140=p.naturals 140:=call.1.naturals 140 (by decide)
    rw [kept]
    simp [p,formationInitialize]
  let r:=formationSampleStart q
  have er : runFrom formationProgram A tape q 10=r:=
    formation_sample_start_steps A tape q call.2.1 call.1.status zero
  have suffix : (∀t,t≤(10*n*n+3)+10 → ∀r,(runFrom formationProgram A tape p t).naturals r≤M^(2^16)):=
    prefix_naturals_append A tape p q (10*n*n+3) 10 (M^(2^16)) rfl qNat.1
      (fun t ht j=>formation_control_prefix_naturals A tape q M hM literal qNat.2 t (by omega) j)
  have full:=prefix_naturals_append A tape s p 9 ((10*n*n+3)+10) (M^(2^16)) ep
    (fun t ht j=>formation_control_prefix_naturals A tape s M hM literal hNat t (by omega) j) suffix
  constructor
  · simpa only [show 9+((10*n*n+3)+10)=10*n*n+22 by omega] using full
  · rw [show 10*n*n+22=9+((10*n*n+3)+10) by omega,runFrom_add,ep,runFrom_add,er]
    exact formation_sample_start_natural_reset q M qNat.2

end SchurFormal.InitialFormationVM


