module
public import Schur.MatrixMultiplyStorage
public import Schur.ExecutionComposition
public section
namespace SchurFormal.CopyVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

@[expose] def copyProgram : Program where
  extraLabels := 40
  realRegisters := 2
  extraNaturals := 17
  literals := 1
  constants := fun _ => 0
  code := fun pc => match pc.val with
    | 0 => .natural 17 0 1
    | 1 => .natural 18 1 2
    | 2 => .natural 19 2 3
    | 3 => .natural 13 0 4
    | 4 => .naturalLess 13 3 5 40
    | 5 => .natural 14 0 6
    | 6 => .naturalLess 14 4 7 35
    | 7 => .naturalArithmetic .add 15 9 13 8
    | 8 => .naturalArithmetic .mul 15 7 15 9
    | 9 => .naturalArithmetic .add 15 15 10 10
    | 10 => .naturalArithmetic .add 15 15 14 11
    | 11 => .naturalArithmetic .mul 16 15 19 12
    | 12 => .naturalArithmetic .add 16 16 5 13
    | 13 => .load 0 16 14
    | 14 => .naturalArithmetic .add 16 16 18 15
    | 15 => .load 1 16 16
    | 16 => .naturalArithmetic .add 15 11 13 17
    | 17 => .naturalArithmetic .mul 15 8 15 18
    | 18 => .naturalArithmetic .add 15 15 12 19
    | 19 => .naturalArithmetic .add 15 15 14 20
    | 20 => .naturalArithmetic .mul 16 15 19 21
    | 21 => .naturalArithmetic .add 16 16 6 22
    | 22 => .store 16 0 23
    | 23 => .naturalArithmetic .add 16 16 18 24
    | 24 => .store 16 1 25
    | 25 => .naturalArithmetic .add 14 14 18 6
    | 35 => .naturalArithmetic .add 13 13 18 4
    | _ => .halt 6

instance copyProgram_realRegisters_neZero : NeZero copyProgram.realRegisters :=
  ⟨by change (2 : ℕ)≠0; decide⟩

structure EntryReady (s : MachineState copyProgram)
    (rows cols source target sourceStride targetStride sourceRow sourceCol targetRow targetCol i j : ℕ) : Prop where
  pc : s.pc=6
  status : s.status=.running
  rows : s.naturals 3=rows
  cols : s.naturals 4=cols
  source : s.naturals 5=source
  target : s.naturals 6=target
  sourceStride : s.naturals 7=sourceStride
  targetStride : s.naturals 8=targetStride
  sourceRow : s.naturals 9=sourceRow
  sourceCol : s.naturals 10=sourceCol
  targetRow : s.naturals 11=targetRow
  targetCol : s.naturals 12=targetCol
  row : s.naturals 13=i
  column : s.naturals 14=j
  zero : s.naturals 17=0
  one : s.naturals 18=1
  two : s.naturals 19=2

@[expose] def entryAfter (s : MachineState copyProgram)
    (source target sourceStride targetStride sourceRow sourceCol targetRow targetCol i j : ℕ) :
    MachineState copyProgram :=
  let src := MultiplyVM.address source sourceStride (sourceRow+i) (sourceCol+j)
  let dst := MultiplyVM.address target targetStride (targetRow+i) (targetCol+j)
  { s with
    pc := 6
    reals := Function.update (Function.update s.reals 0 (s.memory src)) 1 (s.memory (src+1))
    naturals := Function.update (Function.update (Function.update s.naturals
      15 (targetStride*(targetRow+i)+(targetCol+j))) 16 (dst+1)) 14 (j+1)
    memory := Function.update (Function.update s.memory dst (s.memory src)) (dst+1) (s.memory (src+1)) }

set_option maxRecDepth 65536 in
set_option maxHeartbeats 700000 in
theorem entry_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram)
    (rows cols source target sourceStride targetStride sourceRow sourceCol targetRow targetCol i j : ℕ)
    (h : EntryReady s rows cols source target sourceStride targetStride sourceRow sourceCol targetRow targetCol i j)
    (hj : j < cols) :
    runFrom copyProgram A tape s 20=
      entryAfter s source target sourceStride targetStride sourceRow sourceCol targetRow targetCol i j := by
  rcases h with ⟨hpc,hs,hrows,hcols,hsource,htarget,hss,hts,hsr,hsc,htr,htc,hi,hjreg,hzero,hone,htwo⟩
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,copyProgram,naturalOperation,hpc,hs,hrows,hcols,hsource,
    htarget,hss,hts,hsr,hsc,htr,htc,hi,hjreg,hzero,hone,htwo,hj,entryAfter,MultiplyVM.address,Nat.add_assoc]
  funext reg
  fin_cases reg <;> simp [Fin.ext_iff,copyProgram]

theorem entryAfter_ready (s : MachineState copyProgram)
    (rows cols source target sourceStride targetStride sourceRow sourceCol targetRow targetCol i j : ℕ)
    (h : EntryReady s rows cols source target sourceStride targetStride sourceRow sourceCol targetRow targetCol i j) :
    EntryReady (entryAfter s source target sourceStride targetStride sourceRow sourceCol targetRow targetCol i j)
      rows cols source target sourceStride targetStride sourceRow sourceCol targetRow targetCol i (j+1) := by
  rcases h with ⟨hpc,hs,hrows,hcols,hsource,htarget,hss,hts,hsr,hsc,htr,htc,hi,hjreg,hzero,hone,htwo⟩
  constructor <;> simp [entryAfter,Fin.ext_iff,copyProgram,hs,hrows,hcols,hsource,htarget,
    hss,hts,hsr,hsc,htr,htc,hi,hzero,hone,htwo]
end SchurFormal.CopyVM

namespace SchurFormal.CopyVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

structure Config where
  rows : ℕ
  cols : ℕ
  source : ℕ
  target : ℕ
  sourceStride : ℕ
  targetStride : ℕ
  sourceRow : ℕ
  sourceCol : ℕ
  targetRow : ℕ
  targetCol : ℕ

abbrev cfgEntryAfter (s : MachineState copyProgram) (c : Config) (i j : ℕ) :
    MachineState copyProgram :=
  entryAfter s c.source c.target c.sourceStride c.targetStride c.sourceRow c.sourceCol c.targetRow c.targetCol i j

abbrev CfgEntryReady (s : MachineState copyProgram) (c : Config) (i j : ℕ) : Prop :=
  EntryReady s c.rows c.cols c.source c.target c.sourceStride c.targetStride c.sourceRow c.sourceCol c.targetRow c.targetCol i j

@[expose] def columnsAfter (s : MachineState copyProgram) (c : Config) (i j : ℕ) :
    ℕ→MachineState copyProgram
  | 0 => s
  | k+1 => columnsAfter (cfgEntryAfter s c i j) c i (j+1) k

theorem columnsAfter_ready (s : MachineState copyProgram) (c : Config) (i j k : ℕ)
    (h : CfgEntryReady s c i j) :
    CfgEntryReady (columnsAfter s c i j k) c i (j+k) := by
  induction k generalizing s j with
  | zero => simpa only [columnsAfter,Nat.add_zero] using h
  | succ k ih =>
    have ht := ih (cfgEntryAfter s c i j) (j+1) (entryAfter_ready _ _ _ _ _ _ _ _ _ _ _ _ _ h)
    simpa only [columnsAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem columns_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (i j k : ℕ)
    (h : CfgEntryReady s c i j) (hj : j+k ≤ c.cols) :
    runFrom copyProgram A tape s (20*k)=columnsAfter s c i j k := by
  induction k generalizing s j with
  | zero => rfl
  | succ k ih =>
    rw [show 20*(k+1)=20+20*k by omega,MultiplyVM.runFrom_add,
      entry_steps A tape s c.rows c.cols c.source c.target c.sourceStride c.targetStride
        c.sourceRow c.sourceCol c.targetRow c.targetCol i j h (by omega)]
    exact ih (cfgEntryAfter s c i j) (j+1) (entryAfter_ready _ _ _ _ _ _ _ _ _ _ _ _ _ h) (by omega)

structure RowReady (s : MachineState copyProgram) (c : Config) (i : ℕ) : Prop where
  pc : s.pc=4
  status : s.status=.running
  rows : s.naturals 3=c.rows
  cols : s.naturals 4=c.cols
  source : s.naturals 5=c.source
  target : s.naturals 6=c.target
  sourceStride : s.naturals 7=c.sourceStride
  targetStride : s.naturals 8=c.targetStride
  sourceRow : s.naturals 9=c.sourceRow
  sourceCol : s.naturals 10=c.sourceCol
  targetRow : s.naturals 11=c.targetRow
  targetCol : s.naturals 12=c.targetCol
  row : s.naturals 13=i
  zero : s.naturals 17=0
  one : s.naturals 18=1
  two : s.naturals 19=2

@[expose] def rowStartAfter (s : MachineState copyProgram) : MachineState copyProgram :=
  {s with pc := 6,naturals := Function.update s.naturals 14 0}

theorem row_start_ready (s : MachineState copyProgram) (c : Config) (i : ℕ)
    (h : RowReady s c i) : CfgEntryReady (rowStartAfter s) c i 0 := by
  rcases h with ⟨hpc,hs,hrows,hcols,hsource,htarget,hss,hts,hsr,hsc,htr,htc,hi,hzero,hone,htwo⟩
  constructor <;> simp [rowStartAfter,Fin.ext_iff,copyProgram,hs,hrows,hcols,hsource,htarget,
    hss,hts,hsr,hsc,htr,htc,hi,hzero,hone,htwo]

theorem row_start_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (i : ℕ)
    (h : RowReady s c i) (hi : i < c.rows) :
    runFrom copyProgram A tape s 2=rowStartAfter s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,copyProgram,h.pc,h.status,h.rows,h.row,hi,rowStartAfter]

@[expose] def rowExitAfter (s : MachineState copyProgram) (i : ℕ) : MachineState copyProgram :=
  {s with pc := 4,naturals := Function.update s.naturals 13 (i+1)}

theorem row_exit_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (i : ℕ)
    (h : CfgEntryReady s c i c.cols) :
    runFrom copyProgram A tape s 2=rowExitAfter s i := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,copyProgram,naturalOperation,h.pc,h.status,h.cols,h.column,
    h.row,h.one,rowExitAfter]

@[expose] def rowAfter (s : MachineState copyProgram) (c : Config) (i : ℕ) : MachineState copyProgram :=
  rowExitAfter (columnsAfter (rowStartAfter s) c i 0 c.cols) i

theorem row_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (i : ℕ)
    (h : RowReady s c i) (hi : i < c.rows) :
    runFrom copyProgram A tape s (20*c.cols+4)=rowAfter s c i := by
  let t := rowStartAfter s
  let z := columnsAfter t c i 0 c.cols
  have ht : CfgEntryReady t c i 0 := row_start_ready s c i h
  have hz : CfgEntryReady z c i c.cols := by
    simpa only [Nat.zero_add] using columnsAfter_ready t c i 0 c.cols ht
  have hstart := row_start_steps A tape s c i h hi
  have hcols : runFrom copyProgram A tape t (20*c.cols)=z := columns_steps A tape t c i 0 c.cols ht (by omega)
  have hexit := row_exit_steps A tape z c i hz
  have hsplit : runFrom copyProgram A tape s (20*c.cols+4)=
      runFrom copyProgram A tape (runFrom copyProgram A tape (runFrom copyProgram A tape s 2) (20*c.cols)) 2 := by
    rw [← MultiplyVM.runFrom_add,← MultiplyVM.runFrom_add]
    congr 1
    omega
  rw [hsplit,hstart,hcols,hexit]
  rfl

theorem rowAfter_ready (s : MachineState copyProgram) (c : Config) (i : ℕ)
    (h : RowReady s c i) : RowReady (rowAfter s c i) c (i+1) := by
  let z := columnsAfter (rowStartAfter s) c i 0 c.cols
  have hz : CfgEntryReady z c i c.cols := by
    simpa only [Nat.zero_add] using columnsAfter_ready (rowStartAfter s) c i 0 c.cols (row_start_ready s c i h)
  change RowReady (rowExitAfter z i) c (i+1)
  constructor <;> simp [rowExitAfter,Fin.ext_iff,copyProgram,hz.status,hz.rows,hz.cols,hz.source,hz.target,
    hz.sourceStride,hz.targetStride,hz.sourceRow,hz.sourceCol,hz.targetRow,hz.targetCol,hz.zero,hz.one,hz.two]
end SchurFormal.CopyVM

namespace SchurFormal.CopyVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

@[expose] def rowsAfter (s : MachineState copyProgram) (c : Config) (i : ℕ) : ℕ→MachineState copyProgram
  | 0 => s
  | k+1 => rowsAfter (rowAfter s c i) c (i+1) k

theorem rowsAfter_ready (s : MachineState copyProgram) (c : Config) (i k : ℕ)
    (h : RowReady s c i) : RowReady (rowsAfter s c i k) c (i+k) := by
  induction k generalizing s i with
  | zero => simpa only [rowsAfter,Nat.add_zero] using h
  | succ k ih =>
    have ht := ih (rowAfter s c i) (i+1) (rowAfter_ready s c i h)
    simpa only [rowsAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem rows_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (i k : ℕ)
    (h : RowReady s c i) (hi : i+k ≤ c.rows) :
    runFrom copyProgram A tape s ((20*c.cols+4)*k)=rowsAfter s c i k := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    rw [show (20*c.cols+4)*(k+1)=(20*c.cols+4)+(20*c.cols+4)*k by ring,MultiplyVM.runFrom_add,
      row_steps A tape s c i h (by omega)]
    exact ih (rowAfter s c i) (i+1) (rowAfter_ready s c i h) (by omega)

structure Inputs (s : MachineState copyProgram) (c : Config) : Prop where
  status : s.status=.running
  rows : s.naturals 3=c.rows
  cols : s.naturals 4=c.cols
  source : s.naturals 5=c.source
  target : s.naturals 6=c.target
  sourceStride : s.naturals 7=c.sourceStride
  targetStride : s.naturals 8=c.targetStride
  sourceRow : s.naturals 9=c.sourceRow
  sourceCol : s.naturals 10=c.sourceCol
  targetRow : s.naturals 11=c.targetRow
  targetCol : s.naturals 12=c.targetCol

@[expose] def setupAfter (s : MachineState copyProgram) : MachineState copyProgram :=
  {s with
    pc := 4
    naturals := Function.update (Function.update (Function.update (Function.update s.naturals 17 0) 18 1) 19 2) 13 0}

set_option maxRecDepth 65536 in
theorem setup_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom copyProgram A tape s 4=setupAfter s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,copyProgram,hpc,hs,setupAfter]

theorem setup_ready (s : MachineState copyProgram) (c : Config) (h : Inputs s c) :
    RowReady (setupAfter s) c 0 := by
  constructor <;> simp [setupAfter,Fin.ext_iff,copyProgram,h.status,h.rows,h.cols,h.source,h.target,
    h.sourceStride,h.targetStride,h.sourceRow,h.sourceCol,h.targetRow,h.targetCol]

@[expose] def returnAfter (s : MachineState copyProgram) : MachineState copyProgram := {s with pc := 40}

theorem return_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (h : RowReady s c c.rows) :
    runFrom copyProgram A tape s 1=returnAfter s := by
  simp [runFrom,transition,copyProgram,h.pc,h.status,h.rows,h.row,returnAfter]

@[expose] def copyAfter (s : MachineState copyProgram) (c : Config) : MachineState copyProgram :=
  returnAfter (rowsAfter (setupAfter s) c 0 c.rows)

theorem copy_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (h : Inputs s c) (hpc : s.pc=0) :
    runFrom copyProgram A tape s ((20*c.cols+4)*c.rows+5)=copyAfter s c := by
  have ht := setup_ready s c h
  have hstart := setup_steps A tape s hpc h.status
  have hrows := rows_steps A tape (setupAfter s) c 0 c.rows ht (by omega)
  have hend : RowReady (rowsAfter (setupAfter s) c 0 c.rows) c c.rows := by
    simpa only [Nat.zero_add] using rowsAfter_ready (setupAfter s) c 0 c.rows ht
  have hret := return_steps A tape _ c hend
  have hsplit : runFrom copyProgram A tape s ((20*c.cols+4)*c.rows+5)=
      runFrom copyProgram A tape (runFrom copyProgram A tape
        (runFrom copyProgram A tape s 4) ((20*c.cols+4)*c.rows)) 1 := by
    rw [← MultiplyVM.runFrom_add,← MultiplyVM.runFrom_add]
    congr 1
    omega
  rw [hsplit,hstart,hrows,hret]
  rfl

theorem columnsAfter_frame (s : MachineState copyProgram) (c : Config) (i j k : ℕ) :
    (columnsAfter s c i j k).precision=s.precision ∧
      (columnsAfter s c i j k).usedBits=s.usedBits ∧
      (columnsAfter s c i j k).status=s.status := by
  induction k generalizing s j with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih => exact ih (cfgEntryAfter s c i j) (j+1)

theorem rowsAfter_frame (s : MachineState copyProgram) (c : Config) (i k : ℕ) :
    (rowsAfter s c i k).precision=s.precision ∧
      (rowsAfter s c i k).usedBits=s.usedBits ∧
      (rowsAfter s c i k).status=s.status := by
  induction k generalizing s i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have ht := ih (rowAfter s c i) (i+1)
    have hr := columnsAfter_frame (rowStartAfter s) c i 0 c.cols
    exact ⟨ht.1.trans hr.1,ht.2.1.trans hr.2.1,ht.2.2.trans hr.2.2⟩

theorem copyAfter_frame (s : MachineState copyProgram) (c : Config) :
    (copyAfter s c).pc=40 ∧ (copyAfter s c).precision=s.precision ∧
      (copyAfter s c).usedBits=s.usedBits ∧ (copyAfter s c).status=s.status := by
  have h := rowsAfter_frame (setupAfter s) c 0 c.rows
  exact ⟨rfl,h.1,h.2.1,h.2.2⟩

theorem copy_prefix_avoids_return {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (h : Inputs s c) (hpc : s.pc=0) :
    ∀ i < (20*c.cols+4)*c.rows+5,(runFrom copyProgram A tape s i).pc≠40 := by
  have hRun := copy_steps A tape s c h hpc
  have hStatus : (runFrom copyProgram A tape s ((20*c.cols+4)*c.rows+5)).status=.running := by
    rw [hRun,(copyAfter_frame s c).2.2.2]
    exact h.status
  exact runFrom_prefix_avoids_halt A tape s _ hStatus 40 6 rfl
end SchurFormal.CopyVM
