module
public import Schur.MatrixMultiplyProgram
public import Schur.ExecutionComposition
public section
namespace SchurFormal.CellMidpointVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

@[expose] def midpointProgram : Program where
  extraLabels := 6
  realRegisters := 6
  extraNaturals := 2
  literals := 1
  constants := fun _ => 0
  code := fun pc => match pc.val with
    | 0 => .natural 4 1 1
    | 1 => .naturalLess 3 4 2 4
    | 2 => .arithmetic .add 5 0 1 3
    | 3 => .arithmetic .div 5 5 4 6
    | 4 => .arithmetic .add 5 2 3 5
    | 5 => .arithmetic .div 5 5 4 6
    | _ => .halt 0

instance midpointProgram_realRegisters_neZero : NeZero midpointProgram.realRegisters :=
  ⟨by change (6 : ℕ)≠0; decide⟩

@[expose] noncomputable def midpointAfter (s : MachineState midpointProgram) (b : ℕ)
    (horizontal : Bool) : MachineState midpointProgram :=
  let lo := if horizontal then realValue (s.reals 2) else realValue (s.reals 0)
  let hi := if horizontal then realValue (s.reals 3) else realValue (s.reals 1)
  {s with
    pc := 6
    reals := Function.update s.reals 5 (roundBits b (realValue (roundBits b (lo+hi))/2))
    naturals := Function.update s.naturals 4 1}

set_option maxRecDepth 65536 in
theorem midpoint_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState midpointProgram) (b : ℕ) (horizontal : Bool)
    (hpc : s.pc=0) (hs : s.status=.running) (hb : s.precision=some b)
    (hh : s.naturals 3=if horizontal then 1 else 0) (h2 : realValue (s.reals 4)=2) :
    runFrom midpointProgram A tape s 4=midpointAfter s b horizontal := by
  cases horizontal <;> apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,midpointProgram,naturalOperation,realOperation,
    hpc,hs,hb,hh,h2,midpointAfter,Fin.ext_iff]

theorem midpointAfter_frame (s : MachineState midpointProgram) (b : ℕ) (horizontal : Bool) :
    (midpointAfter s b horizontal).pc=6 ∧
      (midpointAfter s b horizontal).memory=s.memory ∧
      (midpointAfter s b horizontal).precision=s.precision ∧
      (midpointAfter s b horizontal).usedBits=s.usedBits ∧
      (midpointAfter s b horizontal).status=s.status := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem midpoint_prefix_avoids_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState midpointProgram) (b : ℕ) (horizontal : Bool)
    (hpc : s.pc=0) (hs : s.status=.running) (hb : s.precision=some b)
    (hh : s.naturals 3=if horizontal then 1 else 0) (h2 : realValue (s.reals 4)=2) :
    ∀i,i < 4 → (runFrom midpointProgram A tape s i).pc≠6 := by
  have hActive : (runFrom midpointProgram A tape s 4).status=.running := by
    rw [midpoint_steps A tape s b horizontal hpc hs hb hh h2]
    exact hs
  exact runFrom_prefix_avoids_halt A tape s 4 hActive 6 0 rfl
end SchurFormal.CellMidpointVM
