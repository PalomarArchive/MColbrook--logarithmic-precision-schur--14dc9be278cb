module
public import Schur.MatrixMultiplyProgram
public import Schur.ExecutionComposition
public section
namespace SchurFormal.InputMatrixVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def inputProgram : Program where
  extraLabels:=10
  realRegisters:=1
  extraNaturals:=5
  literals:=1
  constants:=fun _ => 0
  code:=fun pc=>match pc.val with
    | 0=>.natural 5 1 1
    | 1=>.natural 6 0 2
    | 2=>.naturalLess 6 3 3 10
    | 3=>.matrixInput 0 6 4
    | 4=>.naturalArithmetic .add 7 4 6 5
    | 5=>.store 7 0 6
    | 6=>.naturalArithmetic .add 6 6 5 2
    | _=>.halt 4

instance : NeZero inputProgram.realRegisters:=⟨by decide⟩

structure Ready (s : MachineState inputProgram) (b count base i : ℕ) : Prop where
  pc : s.pc=2
  status : s.status=.running
  precision : s.precision=some b
  count : s.naturals 3=count
  base : s.naturals 4=base
  one : s.naturals 5=1
  index : s.naturals 6=i

@[expose] noncomputable def stepAfter {n : ℕ} (b : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) (s : MachineState inputProgram)
    (base i : ℕ) : MachineState inputProgram :=
  let value:=roundBits b (inputReal A i)
  {s with
    pc:=2
    reals:=Function.update s.reals 0 value
    naturals:=Function.update (Function.update s.naturals 7 (base+i)) 6 (i+1)
    memory:=Function.update s.memory (base+i) value}

set_option maxRecDepth 65536 in
theorem step_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap → Bool) (s : MachineState inputProgram)
    (b count base i : ℕ) (h : Ready s b count base i) (hi : i<count) :
    runFrom inputProgram A tape s 5=stepAfter b A s base i := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,inputProgram,naturalOperation,h.pc,h.status,
    h.precision,h.count,h.base,h.one,h.index,hi,stepAfter]

theorem stepAfter_ready {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (s : MachineState inputProgram) (b count base i : ℕ)
    (h : Ready s b count base i) :
    Ready (stepAfter b A s base i) b count base (i+1) := by
  constructor <;> simp [stepAfter,Fin.ext_iff,inputProgram,h.status,h.precision,
    h.count,h.base,h.one]

@[expose] noncomputable def loopAfter {n : ℕ} (b : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) (s : MachineState inputProgram)
    (base i : ℕ) : ℕ → MachineState inputProgram
  | 0=>s
  | k+1=>loopAfter b A (stepAfter b A s base i) base (i+1) k

theorem loopAfter_ready {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (s : MachineState inputProgram) (b count base i k : ℕ)
    (h : Ready s b count base i) :
    Ready (loopAfter b A s base i k) b count base (i+k) := by
  induction k generalizing s i with
  | zero=>simpa only [loopAfter,Nat.add_zero] using h
  | succ k ih=>
    have ht:=ih (stepAfter b A s base i) (i+1) (stepAfter_ready A s b count base i h)
    simpa only [loopAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem loop_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap → Bool) (s : MachineState inputProgram)
    (b count base i k : ℕ) (h : Ready s b count base i) (hi : i+k≤count) :
    runFrom inputProgram A tape s (5*k)=loopAfter b A s base i k := by
  induction k generalizing s i with
  | zero=>rfl
  | succ k ih=>
    rw [show 5*(k+1)=5+5*k by omega,MultiplyVM.runFrom_add,
      step_steps A tape s b count base i h (by omega)]
    exact ih (stepAfter b A s base i) (i+1)
      (stepAfter_ready A s b count base i h) (by omega)

@[expose] def setupAfter (s : MachineState inputProgram) : MachineState inputProgram :=
  {s with pc:=2,naturals:=Function.update (Function.update s.naturals 5 1) 6 0}

theorem setup_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap → Bool) (s : MachineState inputProgram)
    (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom inputProgram A tape s 2=setupAfter s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,inputProgram,hpc,hs,setupAfter]

theorem setup_ready (s : MachineState inputProgram) (b count base : ℕ)
    (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=count) (hb : s.naturals 4=base) :
    Ready (setupAfter s) b count base 0 := by
  constructor <;> simp [setupAfter,Fin.ext_iff,inputProgram,hs,hp,hc,hb]

@[expose] def returnAfter (s : MachineState inputProgram) : MachineState inputProgram :=
  {s with pc:=10}

theorem return_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap → Bool) (s : MachineState inputProgram)
    (b count base : ℕ) (h : Ready s b count base count) :
    runFrom inputProgram A tape s 1=returnAfter s := by
  simp [runFrom,transition,inputProgram,h.pc,h.status,h.count,h.index,returnAfter]

@[expose] noncomputable def inputAfter {n : ℕ} (b : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) (s : MachineState inputProgram)
    (count base : ℕ) : MachineState inputProgram :=
  returnAfter (loopAfter b A (setupAfter s) base 0 count)

theorem input_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap → Bool) (s : MachineState inputProgram)
    (b count base : ℕ) (hpc : s.pc=0) (hs : s.status=.running)
    (hp : s.precision=some b) (hc : s.naturals 3=count) (hb : s.naturals 4=base) :
    runFrom inputProgram A tape s (5*count+3)=inputAfter b A s count base := by
  have ht:=setup_ready s b count base hs hp hc hb
  have hstart:=setup_steps A tape s hpc hs
  have hloop:=loop_steps A tape (setupAfter s) b count base 0 count ht (by omega)
  have hend : Ready (loopAfter b A (setupAfter s) base 0 count) b count base count := by
    simpa only [Nat.zero_add] using loopAfter_ready A (setupAfter s) b count base 0 count ht
  have hret:=return_steps A tape _ b count base hend
  have hsplit : runFrom inputProgram A tape s (5*count+3)=
      runFrom inputProgram A tape
        (runFrom inputProgram A tape (runFrom inputProgram A tape s 2) (5*count)) 1 := by
    rw [←MultiplyVM.runFrom_add,←MultiplyVM.runFrom_add]
    congr 1
    omega
  rw [hsplit,hstart,hloop,hret]
  rfl

theorem loopAfter_memory {n : ℕ} (b : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (s : MachineState inputProgram) (base i k addr : ℕ) :
    (loopAfter b A s base i k).memory addr=
      if base+i≤addr ∧ addr<base+i+k then roundBits b (inputReal A (addr-base))
      else s.memory addr := by
  induction k generalizing s i with
  | zero=>rw [loopAfter,ite_eq_right (by omega)]
  | succ k ih=>
    rw [loopAfter,ih]
    by_cases ht : base+(i+1)≤addr ∧ addr<base+(i+1)+k
    · rw [ite_eq_left ht,ite_eq_left (by omega)]
    · rw [ite_eq_right ht]
      simp only [stepAfter,Function.update_apply]
      by_cases he : addr=base+i
      · rw [ite_eq_left he,ite_eq_left (by omega)]
        congr 2
        omega
      · rw [ite_eq_right he,ite_eq_right (by omega)]

theorem inputAfter_memory {n : ℕ} (b : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (s : MachineState inputProgram) (count base addr : ℕ) :
    (inputAfter b A s count base).memory addr=
      if base≤addr ∧ addr<base+count then roundBits b (inputReal A (addr-base))
      else s.memory addr := by
  simpa only [inputAfter,returnAfter,setupAfter,Nat.add_zero] using
    loopAfter_memory b A (setupAfter s) base 0 count addr

theorem loopAfter_frame {n : ℕ} (b : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (s : MachineState inputProgram) (base i k : ℕ) :
    (loopAfter b A s base i k).precision=s.precision ∧
      (loopAfter b A s base i k).usedBits=s.usedBits ∧
      (loopAfter b A s base i k).status=s.status := by
  induction k generalizing s i with
  | zero=>exact ⟨rfl,rfl,rfl⟩
  | succ k ih=>exact ih (stepAfter b A s base i) (i+1)

theorem inputAfter_frame {n : ℕ} (b : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (s : MachineState inputProgram) (count base : ℕ) :
    (inputAfter b A s count base).pc=10 ∧
      (inputAfter b A s count base).precision=s.precision ∧
      (inputAfter b A s count base).usedBits=s.usedBits ∧
      (inputAfter b A s count base).status=s.status := by
  have h:=loopAfter_frame b A (setupAfter s) base 0 count
  exact ⟨rfl,h.1,h.2.1,h.2.2⟩

theorem input_prefix_avoids_return {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap → Bool) (s : MachineState inputProgram)
    (b count base : ℕ) (hpc : s.pc=0) (hs : s.status=.running)
    (hp : s.precision=some b) (hc : s.naturals 3=count) (hb : s.naturals 4=base) :
    ∀ i<5*count+3,(runFrom inputProgram A tape s i).pc≠10 := by
  have hRun:=input_steps A tape s b count base hpc hs hp hc hb
  have hStatus : (runFrom inputProgram A tape s (5*count+3)).status=.running := by
    rw [hRun,(inputAfter_frame b A s count base).2.2.2]
    exact hs
  exact runFrom_prefix_avoids_halt A tape s _ hStatus 10 4 rfl

end SchurFormal.InputMatrixVM
