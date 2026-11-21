module
public import Schur.MatrixMultiplyProgram
public import Schur.ExecutionComposition
public section
namespace SchurFormal.BoundaryScanVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- The old partition is scanned from the first coordinate after its leader.
The upper index is checked before every memory access. -/
@[expose] def boundaryScanProgram : Program where
  extraLabels := 15
  realRegisters := 2
  extraNaturals := 8
  literals := 1
  constants := fun _ => 0
  code := fun pc => match pc.val with
    | 0 => .natural 9 0 1
    | 1 => .natural 6 1 2
    | 2 => .naturalArithmetic .add 5 4 6 3
    | 3 => .naturalLess 0 5 14 4
    | 4 => .naturalArithmetic .add 7 3 5 5
    | 5 => .load 1 7 6
    | 6 => .equal 1 0 7 10
    | 7 => .naturalArithmetic .add 5 5 6 3
    | 10 => .naturalArithmetic .add 8 5 9 11
    | 11 => .natural 10 0 15
    | 14 => .natural 10 1 15
    | _ => .halt 8

instance boundaryScanProgram_realRegisters_neZero : NeZero boundaryScanProgram.realRegisters :=
  ⟨by change (2 : ℕ)≠0; decide⟩

structure Ready (s : MachineState boundaryScanProgram) (n marker i : ℕ) : Prop where
  pc : s.pc=3
  status : s.status=.running
  order : s.naturals 0=n
  marker : s.naturals 3=marker
  one : s.naturals 6=1
  zero : s.naturals 9=0
  index : s.naturals 5=i
  realZero : realValue (s.reals 0)=0

@[expose] def zeroAfter (s : MachineState boundaryScanProgram) (marker i : ℕ) :
    MachineState boundaryScanProgram :=
  {s with
    pc := 3
    reals := Function.update s.reals 1 (s.memory (marker+i))
    naturals := Function.update (Function.update s.naturals 7 (marker+i)) 5 (i+1)}

@[expose] def successAfter (s : MachineState boundaryScanProgram) (marker i : ℕ) :
    MachineState boundaryScanProgram :=
  {s with
    pc := 15
    reals := Function.update s.reals 1 (s.memory (marker+i))
    naturals := Function.update (Function.update (Function.update s.naturals 7 (marker+i)) 8 i) 10 0}

@[expose] def abortAfter (s : MachineState boundaryScanProgram) :
    MachineState boundaryScanProgram :=
  {s with pc := 15,naturals := Function.update s.naturals 10 1}

set_option maxRecDepth 65536 in
theorem zero_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (n marker i : ℕ)
    (h : Ready s n marker i) (hi : i ≤ n)
    (hz : realValue (s.memory (marker+i))=0) :
    runFrom boundaryScanProgram A tape s 5=zeroAfter s marker i := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,boundaryScanProgram,naturalOperation,h.pc,h.status,
    h.order,h.marker,h.one,h.zero,h.index,h.realZero,Nat.not_lt.mpr hi,hz,zeroAfter,Nat.add_comm]

set_option maxRecDepth 65536 in
theorem success_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (n marker i : ℕ)
    (h : Ready s n marker i) (hi : i ≤ n)
    (hz : realValue (s.memory (marker+i))≠0) :
    runFrom boundaryScanProgram A tape s 6=successAfter s marker i := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,boundaryScanProgram,naturalOperation,h.pc,h.status,
    h.order,h.marker,h.one,h.zero,h.index,h.realZero,Nat.not_lt.mpr hi,hz,successAfter,Nat.add_comm]

theorem abort_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (n marker i : ℕ)
    (h : Ready s n marker i) (hi : n < i) :
    runFrom boundaryScanProgram A tape s 2=abortAfter s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,boundaryScanProgram,h.pc,h.status,h.order,h.index,hi,abortAfter]

theorem zeroAfter_ready (s : MachineState boundaryScanProgram) (n marker i : ℕ)
    (h : Ready s n marker i) : Ready (zeroAfter s marker i) n marker (i+1) := by
  constructor <;> simp [zeroAfter,Fin.ext_iff,boundaryScanProgram,h.status,h.order,
    h.marker,h.one,h.zero,h.realZero]

@[expose] def loopAfter (s : MachineState boundaryScanProgram) (marker i : ℕ) :
    ℕ→MachineState boundaryScanProgram
  | 0 => s
  | k+1 => loopAfter (zeroAfter s marker i) marker (i+1) k

theorem loopAfter_ready (s : MachineState boundaryScanProgram) (n marker i k : ℕ)
    (h : Ready s n marker i) : Ready (loopAfter s marker i k) n marker (i+k) := by
  induction k generalizing s i with
  | zero => simpa only [loopAfter,Nat.add_zero] using h
  | succ k ih =>
    have ht := ih (zeroAfter s marker i) (i+1) (zeroAfter_ready s n marker i h)
    simpa only [loopAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem loopAfter_memory (s : MachineState boundaryScanProgram) (marker i k : ℕ) :
    (loopAfter s marker i k).memory=s.memory := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih => exact ih (zeroAfter s marker i) (i+1)

theorem loop_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (n marker i k : ℕ)
    (h : Ready s n marker i) (hi : i+k ≤ n+1)
    (hz : ∀j,i ≤ j → j < i+k → realValue (s.memory (marker+j))=0) :
    runFrom boundaryScanProgram A tape s (5*k)=loopAfter s marker i k := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    rw [show 5*(k+1)=5+5*k by omega,MultiplyVM.runFrom_add,
      zero_steps A tape s n marker i h (by omega) (hz i le_rfl (by omega))]
    exact ih (zeroAfter s marker i) (i+1) (zeroAfter_ready s n marker i h) (by omega)
      (by intro j hlo hhi; exact hz j (by omega) (by omega))

@[expose] def setupAfter (s : MachineState boundaryScanProgram) (start : ℕ) :
    MachineState boundaryScanProgram :=
  {s with pc := 3,naturals := Function.update (Function.update (Function.update s.naturals 9 0) 6 1) 5 (start+1)}

set_option maxRecDepth 65536 in
theorem setup_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (start : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hstart : s.naturals 4=start) :
    runFrom boundaryScanProgram A tape s 3=setupAfter s start := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,boundaryScanProgram,naturalOperation,hpc,hs,hstart,setupAfter,Nat.add_comm]

theorem setup_ready (s : MachineState boundaryScanProgram) (n marker start : ℕ)
    (hs : s.status=.running) (hn : s.naturals 0=n) (hm : s.naturals 3=marker)
    (hz : realValue (s.reals 0)=0) :
    Ready (setupAfter s start) n marker (start+1) := by
  constructor <;> simp [setupAfter,Fin.ext_iff,boundaryScanProgram,hs,hn,hm,hz]

@[expose] def scanAfter (s : MachineState boundaryScanProgram) (marker start stop : ℕ) :
    MachineState boundaryScanProgram :=
  successAfter (loopAfter (setupAfter s start) marker (start+1) (stop-(start+1))) marker stop

theorem scan_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (n marker start stop : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hn : s.naturals 0=n)
    (hm : s.naturals 3=marker) (hstart : s.naturals 4=start)
    (hreal : realValue (s.reals 0)=0) (hlo : start < stop) (hhi : stop ≤ n)
    (hz : ∀j,start < j → j < stop → realValue (s.memory (marker+j))=0)
    (hend : realValue (s.memory (marker+stop))≠0) :
    runFrom boundaryScanProgram A tape s (5*(stop-(start+1))+9)=scanAfter s marker start stop := by
  let first := setupAfter s start
  let mid := loopAfter first marker (start+1) (stop-(start+1))
  have hr := setup_ready s n marker start hs hn hm hreal
  have hf : runFrom boundaryScanProgram A tape s 3=first := setup_steps A tape s start hpc hs hstart
  have hl : runFrom boundaryScanProgram A tape first (5*(stop-(start+1)))=mid :=
    loop_steps A tape first n marker (start+1) (stop-(start+1)) hr (by omega)
      (by intro j hj hk; exact hz j (by omega) (by omega))
  have hr' : Ready mid n marker stop := by
    have hh := loopAfter_ready first n marker (start+1) (stop-(start+1)) hr
    simpa only [show start+1+(stop-(start+1))=stop by omega] using hh
  have he : runFrom boundaryScanProgram A tape mid 6=successAfter mid marker stop :=
    success_steps A tape mid n marker stop hr' hhi (by
      dsimp only [mid]
      rw [loopAfter_memory]
      exact hend)
  have hsplit : runFrom boundaryScanProgram A tape s (5*(stop-(start+1))+9)=
      runFrom boundaryScanProgram A tape
        (runFrom boundaryScanProgram A tape (runFrom boundaryScanProgram A tape s 3)
          (5*(stop-(start+1)))) 6 := by
    rw [← MultiplyVM.runFrom_add,← MultiplyVM.runFrom_add]
    congr 1
    omega
  rw [hsplit,hf,hl,he]
  rfl
end SchurFormal.BoundaryScanVM
