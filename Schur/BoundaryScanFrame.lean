module
public import Schur.BoundaryScanProgram
public import Schur.ScalarExecutionFrame
public section
namespace SchurFormal.BoundaryScanVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

theorem boundary_scalar (pc : Fin (boundaryScanProgram.extraLabels+1)) :
    ScalarOnly (boundaryScanProgram.code pc) := by
  simp only [boundaryScanProgram]
  split <;> trivial

theorem boundary_metadata {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (k : ℕ) :
    (runFrom boundaryScanProgram A tape s k).memory=s.memory ∧
      (runFrom boundaryScanProgram A tape s k).precision=s.precision ∧
      (runFrom boundaryScanProgram A tape s k).usedBits=s.usedBits :=
  runFrom_scalar_metadata A tape s k (fun _ _ => boundary_scalar _)

theorem boundary_real_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (k : ℕ)
    (r : Fin boundaryScanProgram.realRegisters) (hr : r≠1) :
    (runFrom boundaryScanProgram A tape s k).reals r=s.reals r := by
  apply runFrom_real_frame
  intro j hj
  generalize (runFrom boundaryScanProgram A tape s j).pc=pc
  fin_cases pc <;> simp [boundaryScanProgram,writesReal,hr,ne_comm]

theorem boundary_natural_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (k : ℕ)
    (r : Fin (boundaryScanProgram.extraNaturals+3)) (hr : r.val<5) :
    (runFrom boundaryScanProgram A tape s k).naturals r=s.naturals r := by
  apply runFrom_natural_frame
  intro j hj
  generalize (runFrom boundaryScanProgram A tape s j).pc=pc
  fin_cases pc <;> simp [boundaryScanProgram,writesNatural,Fin.ext_iff] <;> omega
end SchurFormal.BoundaryScanVM
