module
public import Schur.InitialFormationFrames
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.InputMatrixVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

theorem formation_input_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b base : ℕ)
    (hpc : s.pc=100) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*n*n) (hbase : s.naturals 4=base) :
    let out:=runFrom formationProgram A tape s (10*n*n+3)
    FormationCallFrame s out ∧ out.pc=110 ∧ out.usedBits=s.usedBits ∧
      (∀i j : Fin n,memoryComplex out.memory base n i.val j.val=roundMatrix b A i j) ∧
      ∀a,a<base ∨ base+2*n*n≤a → out.memory a=s.memory a := by
  let e:=formationInputEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  have cost : 10*n*n+3=5*(2*n*n)+3:=by ring
  have run : runFrom inputProgram A tape src (10*n*n+3)=inputAfter b A src (2*n*n) base:=by
    rw [cost]
    exact input_steps A tape src b (2*n*n) base rfl hs hp hc hbase
  have metadata:=inputAfter_frame b A src (2*n*n) base
  have finish :
      (runFrom inputProgram A tape src (10*n*n+3)).pc=10 ∧
      (runFrom inputProgram A tape src (10*n*n+3)).status=.running ∧
      (runFrom inputProgram A tape src (10*n*n+3)).precision=src.precision:=by
    rw [run]
    exact ⟨metadata.1,metadata.2.2.2.trans hs,metadata.2.1⟩
  have frame:=formation_call_transfer e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    10 4 rfl (fun _ h=>h) A tape s (10*n*n+3) hpc finish
  refine ⟨frame.1,frame.2.1,?_,?_,?_⟩
  · rw [frame.2.2.2.1,run]
    exact metadata.2.2.1
  · intro i j
    rw [frame.2.2.1]
    exact congrFun (congrFun (input_program_matrix b A tape src base rfl hs hp hc hbase) i) j
  · intro a ha
    rw [frame.2.2.1,run,inputAfter_memory]
    rw [ite_eq_right (by omega)]
    rfl

end SchurFormal.InitialFormationVM
