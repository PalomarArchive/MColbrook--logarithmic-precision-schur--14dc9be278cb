module
public import Schur.InitialFormationInputCall
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem formation_prepare_sampler_memory {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b input : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hn : s.naturals 128=n) (hi : s.naturals 129=input) :
    ∀a,a < input ∨ input+2*n*n≤a →
      (runFrom formationProgram A tape s (10*n*n+22)).memory a=s.memory a := by
  let p:=formationInitialize s
  have initialRun : runFrom formationProgram A tape s 9=p:=formation_initialize_steps A tape s hpc hs
  have p3 : p.naturals 3=2*n*n:=by simp [p,formationInitialize,hn,Nat.mul_comm,Nat.mul_assoc]
  have p4 : p.naturals 4=input:=by simp [p,formationInitialize,hi]
  have inputCall:=formation_input_call A tape p b input rfl hs hp p3 p4
  let q:=runFrom formationProgram A tape p (10*n*n+3)
  have zero : q.naturals 140=0:=by
    have kept : q.naturals 140=p.naturals 140:=inputCall.1.naturals 140 (by decide)
    rw [kept]
    simp [p,formationInitialize]
  have execution : runFrom formationProgram A tape s (10*n*n+22)=formationSampleStart q:=by
    rw [show 10*n*n+22=9+((10*n*n+3)+10) by omega,runFrom_add,initialRun,runFrom_add]
    exact formation_sample_start_steps A tape q inputCall.2.1 inputCall.1.status zero
  rw [execution]
  intro a ha
  exact inputCall.2.2.2.2 a ha

end SchurFormal.InitialFormationVM
