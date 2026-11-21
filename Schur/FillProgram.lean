module
public import Schur.MatrixMultiplyProgram
public import Schur.ExecutionComposition
public section
namespace SchurFormal.FillVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

@[expose] def fillProgram : Program where
  extraLabels := 10
  realRegisters := 1
  extraNaturals := 5
  literals := 1
  constants := fun _ => 0
  code := fun pc => match pc.val with
    | 0 => .natural 5 1 1
    | 1 => .natural 6 0 2
    | 2 => .naturalLess 6 3 3 10
    | 3 => .naturalArithmetic .add 7 4 6 4
    | 4 => .store 7 0 5
    | 5 => .naturalArithmetic .add 6 6 5 2
    | _ => .halt 4

instance fillProgram_realRegisters_neZero : NeZero fillProgram.realRegisters :=
  ⟨by change (1 : ℕ)≠0; decide⟩

structure Ready (s : MachineState fillProgram) (count base i : ℕ) : Prop where
  pc : s.pc=2
  status : s.status=.running
  count : s.naturals 3=count
  base : s.naturals 4=base
  one : s.naturals 5=1
  index : s.naturals 6=i

@[expose] def stepAfter (s : MachineState fillProgram) (base i : ℕ) : MachineState fillProgram :=
  {s with
    pc := 2
    naturals := Function.update (Function.update s.naturals 7 (base+i)) 6 (i+1)
    memory := Function.update s.memory (base+i) (s.reals 0)}

set_option maxRecDepth 65536 in
theorem step_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState fillProgram) (count base i : ℕ)
    (h : Ready s count base i) (hi : i < count) :
    runFrom fillProgram A tape s 4=stepAfter s base i := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,fillProgram,naturalOperation,h.pc,h.status,h.count,h.base,h.one,h.index,hi,stepAfter]

theorem stepAfter_ready (s : MachineState fillProgram) (count base i : ℕ)
    (h : Ready s count base i) : Ready (stepAfter s base i) count base (i+1) := by
  constructor <;> simp [stepAfter,Fin.ext_iff,fillProgram,h.status,h.count,h.base,h.one]

@[expose] def loopAfter (s : MachineState fillProgram) (base i : ℕ) : ℕ→MachineState fillProgram
  | 0 => s
  | k+1 => loopAfter (stepAfter s base i) base (i+1) k

theorem loopAfter_ready (s : MachineState fillProgram) (count base i k : ℕ)
    (h : Ready s count base i) : Ready (loopAfter s base i k) count base (i+k) := by
  induction k generalizing s i with
  | zero => simpa only [loopAfter,Nat.add_zero] using h
  | succ k ih =>
    have ht := ih (stepAfter s base i) (i+1) (stepAfter_ready s count base i h)
    simpa only [loopAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem loop_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState fillProgram) (count base i k : ℕ)
    (h : Ready s count base i) (hi : i+k ≤ count) :
    runFrom fillProgram A tape s (4*k)=loopAfter s base i k := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    rw [show 4*(k+1)=4+4*k by omega,MultiplyVM.runFrom_add,step_steps A tape s count base i h (by omega)]
    exact ih (stepAfter s base i) (i+1) (stepAfter_ready s count base i h) (by omega)

@[expose] def setupAfter (s : MachineState fillProgram) : MachineState fillProgram :=
  {s with pc := 2,naturals := Function.update (Function.update s.naturals 5 1) 6 0}

theorem setup_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState fillProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom fillProgram A tape s 2=setupAfter s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,fillProgram,hpc,hs,setupAfter]

theorem setup_ready (s : MachineState fillProgram) (count base : ℕ)
    (hs : s.status=.running) (hc : s.naturals 3=count) (hb : s.naturals 4=base) :
    Ready (setupAfter s) count base 0 := by
  constructor <;> simp [setupAfter,Fin.ext_iff,fillProgram,hs,hc,hb]

@[expose] def returnAfter (s : MachineState fillProgram) : MachineState fillProgram := {s with pc := 10}

theorem return_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState fillProgram) (count base : ℕ) (h : Ready s count base count) :
    runFrom fillProgram A tape s 1=returnAfter s := by
  simp [runFrom,transition,fillProgram,h.pc,h.status,h.count,h.index,returnAfter]

@[expose] def fillAfter (s : MachineState fillProgram) (count base : ℕ) : MachineState fillProgram :=
  returnAfter (loopAfter (setupAfter s) base 0 count)

theorem fill_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState fillProgram) (count base : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hc : s.naturals 3=count) (hb : s.naturals 4=base) :
    runFrom fillProgram A tape s (4*count+3)=fillAfter s count base := by
  have ht := setup_ready s count base hs hc hb
  have hstart := setup_steps A tape s hpc hs
  have hloop := loop_steps A tape (setupAfter s) count base 0 count ht (by omega)
  have hend : Ready (loopAfter (setupAfter s) base 0 count) count base count := by
    simpa only [Nat.zero_add] using loopAfter_ready (setupAfter s) count base 0 count ht
  have hret := return_steps A tape _ count base hend
  have hsplit : runFrom fillProgram A tape s (4*count+3)=
      runFrom fillProgram A tape (runFrom fillProgram A tape (runFrom fillProgram A tape s 2) (4*count)) 1 := by
    rw [← MultiplyVM.runFrom_add,← MultiplyVM.runFrom_add]
    congr 1
    omega
  rw [hsplit,hstart,hloop,hret]
  rfl

theorem loopAfter_memory (s : MachineState fillProgram) (base i k addr : ℕ) :
    (loopAfter s base i k).memory addr=
      if base+i ≤ addr ∧ addr < base+i+k then s.reals 0 else s.memory addr := by
  induction k generalizing s i with
  | zero => rw [loopAfter,ite_eq_right (by omega)]
  | succ k ih =>
    rw [loopAfter,ih]
    by_cases ht : base+(i+1) ≤ addr ∧ addr < base+(i+1)+k
    · rw [ite_eq_left ht,ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right ht]
      simp only [stepAfter,Function.update_apply]
      have he : (addr=base+i) ↔ (base+i ≤ addr ∧ addr < base+i+(k+1)) := by omega
      simp only [he]

theorem fillAfter_memory (s : MachineState fillProgram) (count base addr : ℕ) :
    (fillAfter s count base).memory addr=
      if base ≤ addr ∧ addr < base+count then s.reals 0 else s.memory addr := by
  simpa only [fillAfter,returnAfter,setupAfter,Nat.add_zero] using loopAfter_memory (setupAfter s) base 0 count addr

theorem loopAfter_frame (s : MachineState fillProgram) (base i k : ℕ) :
    (loopAfter s base i k).precision=s.precision ∧ (loopAfter s base i k).usedBits=s.usedBits ∧
      (loopAfter s base i k).status=s.status := by
  induction k generalizing s i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih => exact ih (stepAfter s base i) (i+1)

theorem fillAfter_frame (s : MachineState fillProgram) (count base : ℕ) :
    (fillAfter s count base).pc=10 ∧ (fillAfter s count base).precision=s.precision ∧
      (fillAfter s count base).usedBits=s.usedBits ∧ (fillAfter s count base).status=s.status := by
  have h := loopAfter_frame (setupAfter s) base 0 count
  exact ⟨rfl,h.1,h.2.1,h.2.2⟩

theorem fill_prefix_avoids_return {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState fillProgram) (count base : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hc : s.naturals 3=count) (hb : s.naturals 4=base) :
    ∀ i < 4*count+3,(runFrom fillProgram A tape s i).pc≠10 := by
  have hRun := fill_steps A tape s count base hpc hs hc hb
  have hStatus : (runFrom fillProgram A tape s (4*count+3)).status=.running := by
    rw [hRun,(fillAfter_frame s count base).2.2.2]
    exact hs
  exact runFrom_prefix_avoids_halt A tape s _ hStatus 10 4 rfl

theorem fill_program_memory {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState fillProgram) (count base : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hc : s.naturals 3=count) (hb : s.naturals 4=base) :
    ∀ addr,(runFrom fillProgram A tape s (4*count+3)).memory addr=
      if base ≤ addr ∧ addr < base+count then s.reals 0 else s.memory addr := by
  rw [fill_steps A tape s count base hpc hs hc hb]
  exact fillAfter_memory s count base

end SchurFormal.FillVM
