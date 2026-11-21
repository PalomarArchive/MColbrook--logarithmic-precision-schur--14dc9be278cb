module
public import Schur.RunFromBitBounds
public import Schur.LocalSplitDescriptorUnique
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def SplitBitCheckpoint {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap) (s : MachineState splitProgram) : Prop :=
  ∃steps,let t:=runFrom splitProgram A tape s steps
    t.status=.running ∧t.usedBits=s.usedBits ∧(t.pc=5999 ∨t.pc=3219)

theorem SplitBitCheckpoint.prepend {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (steps : ℕ)
    (h : SplitBitCheckpoint A tape (runFrom splitProgram A tape s steps))
    (bits : (runFrom splitProgram A tape s steps).usedBits=s.usedBits) : SplitBitCheckpoint A tape s := by
  obtain ⟨later,status,unchanged,outcome⟩:=h
  refine ⟨steps+later,?_⟩
  dsimp only
  rw [runFrom_add]
  exact ⟨status,unchanged.trans bits,outcome⟩

theorem SplitBitCheckpoint.descriptor_bits {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (h : SplitBitCheckpoint A tape s)
    (time : ℕ) (descriptor : (runFrom splitProgram A tape s time).pc=3219)
    (running : (runFrom splitProgram A tape s time).status=.running) :
    (runFrom splitProgram A tape s time).usedBits=s.usedBits := by
  obtain ⟨steps,status,bits,outcome⟩:=h
  rcases outcome with returned|requested
  · exact runFrom_bits_eq_before_active_return A tape s 5999 0 split_program_return steps returned bits time running
  · have equal:=descriptor_index_unique A tape s time steps descriptor running requested status
    rw [equal]
    exact bits

#print axioms SplitBitCheckpoint.prepend
#print axioms SplitBitCheckpoint.descriptor_bits
end SchurFormal.LocalSplitVM.RequestFlow
