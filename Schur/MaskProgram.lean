module
public import Schur.MatrixMultiplyStorage
public import Schur.ExecutionComposition
public import Mathlib.Tactic.FinCases
public section
namespace SchurFormal.MaskVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

/-- A fixed finite scan of boundary markers and matrix rows. All column paths
have equal length. Only entries below the current block leader are zeroed. -/
@[expose] def maskProgram : Program where
  extraLabels := 50
  realRegisters := 2
  extraNaturals := 9
  literals := 1
  constants := fun _ => 0
  code := fun pc => match pc.val with
    | 0 => .natural 5 0 1
    | 1 => .natural 6 1 2
    | 2 => .natural 7 2 3
    | 3 => .literal 0 0 4
    | 4 => .natural 8 0 5
    | 5 => .natural 9 0 8
    | 8 => .naturalLess 8 0 9 50
    | 9 => .naturalArithmetic .add 11 4 8 10
    | 10 => .load 1 11 11
    | 11 => .equal 1 0 12 13
    | 12 => .jump 14
    | 13 => .naturalArithmetic .add 9 8 5 14
    | 14 => .natural 10 0 15
    | 15 => .naturalLess 10 0 16 43
    | 16 => .naturalLess 10 9 17 24
    | 17 => .naturalArithmetic .mul 11 0 8 18
    | 18 => .naturalArithmetic .add 11 11 10 19
    | 19 => .naturalArithmetic .mul 11 11 7 20
    | 20 => .naturalArithmetic .add 11 11 3 21
    | 21 => .store 11 0 22
    | 22 => .naturalArithmetic .add 11 11 6 23
    | 23 => .store 11 0 31
    | 24 => .jump 25
    | 25 => .jump 26
    | 26 => .jump 27
    | 27 => .jump 28
    | 28 => .jump 29
    | 29 => .jump 30
    | 30 => .jump 31
    | 31 => .naturalArithmetic .add 10 10 6 15
    | 43 => .naturalArithmetic .add 8 8 6 8
    | _ => .halt 3

instance maskProgram_realRegisters_neZero : NeZero maskProgram.realRegisters :=
  ⟨by change (2 : ℕ) ≠ 0; decide⟩

@[expose] def columnAfter (s : MachineState maskProgram) (n base i j leader : ℕ) :
    MachineState maskProgram :=
  { s with
    pc := 15
    naturals := Function.update
      (if j < leader then Function.update s.naturals 11 (MultiplyVM.address base n i j+1)
        else s.naturals) 10 (j+1)
    memory := if j < leader then
      Function.update (Function.update s.memory (MultiplyVM.address base n i j) floatZero)
        (MultiplyVM.address base n i j+1) floatZero
      else s.memory }

structure ColumnReady (s : MachineState maskProgram) (n base i j leader : ℕ) : Prop where
  pc : s.pc=15
  status : s.status=.running
  order : s.naturals 0=n
  matrixBase : s.naturals 3=base
  zero : s.naturals 5=0
  one : s.naturals 6=1
  two : s.naturals 7=2
  row : s.naturals 8=i
  leader : s.naturals 9=leader
  column : s.naturals 10=j
  realZero : s.reals 0=floatZero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 500000 in
theorem column_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n base i j leader : ℕ)
    (h : ColumnReady s n base i j leader) (hj : j < n) :
    runFrom maskProgram A tape s 10=columnAfter s n base i j leader := by
  rcases h with ⟨hpc,hs,hn,hbase,hzero,hone,htwo,hi,hl,hjreg,hreal⟩
  by_cases hm : j < leader
  · apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,maskProgram,naturalOperation,hpc,hs,hn,hbase,
      hzero,hone,htwo,hi,hl,hjreg,hreal,hj,hm,columnAfter,MultiplyVM.address]
  · apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,maskProgram,naturalOperation,hpc,hs,hn,hbase,
      hzero,hone,htwo,hi,hl,hjreg,hreal,hj,hm,columnAfter,MultiplyVM.address]

theorem columnAfter_ready (s : MachineState maskProgram) (n base i j leader : ℕ)
    (h : ColumnReady s n base i j leader) :
    ColumnReady (columnAfter s n base i j leader) n base i (j+1) leader := by
  rcases h with ⟨hpc,hs,hn,hbase,hzero,hone,htwo,hi,hl,hjreg,hreal⟩
  constructor <;> by_cases hm : j < leader <;>
    simp [columnAfter,hm,Fin.ext_iff,maskProgram,hs,hn,hbase,hzero,hone,htwo,hi,hl,hreal]

end SchurFormal.MaskVM

namespace SchurFormal.MaskVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

@[expose] def columnsAfter (s : MachineState maskProgram) (n base i j leader : ℕ) :
    ℕ→MachineState maskProgram
  | 0 => s
  | k+1 => columnsAfter (columnAfter s n base i j leader) n base i (j+1) leader k

theorem columnsAfter_ready (s : MachineState maskProgram) (n base i j leader k : ℕ)
    (h : ColumnReady s n base i j leader) :
    ColumnReady (columnsAfter s n base i j leader k) n base i (j+k) leader := by
  induction k generalizing s j with
  | zero => simpa only [columnsAfter,Nat.add_zero] using h
  | succ k ih =>
    have ht := ih (columnAfter s n base i j leader) (j+1)
      (columnAfter_ready s n base i j leader h)
    simpa only [columnsAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem columns_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n base i j leader k : ℕ)
    (h : ColumnReady s n base i j leader) (hj : j+k ≤ n) :
    runFrom maskProgram A tape s (10*k)=columnsAfter s n base i j leader k := by
  induction k generalizing s j with
  | zero => rfl
  | succ k ih =>
    rw [show 10*(k+1)=10+10*k by omega,MultiplyVM.runFrom_add,
      column_steps A tape s n base i j leader h (by omega)]
    exact ih (columnAfter s n base i j leader) (j+1)
      (columnAfter_ready s n base i j leader h) (by omega)

theorem columnAfter_natural (s : MachineState maskProgram) (n base i j leader : ℕ)
    (reg : Fin (maskProgram.extraNaturals+3)) (h10 : reg≠10) (h11 : reg≠11) :
    (columnAfter s n base i j leader).naturals reg=s.naturals reg := by
  by_cases hm : j < leader <;> simp [columnAfter,hm,h10,h11]

theorem columnsAfter_natural (s : MachineState maskProgram) (n base i j leader k : ℕ)
    (reg : Fin (maskProgram.extraNaturals+3)) (h10 : reg≠10) (h11 : reg≠11) :
    (columnsAfter s n base i j leader k).naturals reg=s.naturals reg := by
  induction k generalizing s j with
  | zero => rfl
  | succ k ih =>
    rw [columnsAfter,ih,columnAfter_natural s n base i j leader reg h10 h11]

theorem columnsAfter_frame (s : MachineState maskProgram) (n base i j leader k : ℕ) :
    (columnsAfter s n base i j leader k).reals=s.reals ∧
      (columnsAfter s n base i j leader k).precision=s.precision ∧
      (columnsAfter s n base i j leader k).usedBits=s.usedBits ∧
      (columnsAfter s n base i j leader k).status=s.status := by
  induction k generalizing s j with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ k ih =>
    exact ih (columnAfter s n base i j leader) (j+1)

end SchurFormal.MaskVM

namespace SchurFormal.MaskVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

structure RowReady (s : MachineState maskProgram) (n base marker i leader : ℕ) : Prop where
  pc : s.pc=8
  status : s.status=.running
  order : s.naturals 0=n
  matrixBase : s.naturals 3=base
  markerBase : s.naturals 4=marker
  zero : s.naturals 5=0
  one : s.naturals 6=1
  two : s.naturals 7=2
  row : s.naturals 8=i
  leader : s.naturals 9=leader
  realZero : s.reals 0=floatZero

@[expose] noncomputable def nextLeader (memory : ℕ→BinaryFloat) (marker i leader : ℕ) : ℕ :=
  if realValue (memory (marker+i))=0 then leader else i

@[expose] noncomputable def rowStartAfter (s : MachineState maskProgram) (marker i : ℕ) :
    MachineState maskProgram :=
  { s with
    pc := 15
    reals := Function.update s.reals 1 (s.memory (marker+i))
    naturals := Function.update
      (if realValue (s.memory (marker+i))=0 then Function.update s.naturals 11 (marker+i)
        else Function.update (Function.update s.naturals 11 (marker+i)) 9 i) 10 0 }

set_option maxRecDepth 65536 in
set_option maxHeartbeats 500000 in
theorem row_start_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n base marker i leader : ℕ)
    (h : RowReady s n base marker i leader) (hi : i < n) :
    runFrom maskProgram A tape s 6=rowStartAfter s marker i := by
  rcases h with ⟨hpc,hs,hn,hbase,hmarker,hzero,hone,htwo,hiReg,hl,hreal⟩
  have hz : realValue floatZero=0 := by simp [realValue,floatZero]
  by_cases hm : realValue (s.memory (marker+i))=0
  · apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,maskProgram,naturalOperation,hpc,hs,hn,hbase,
      hmarker,hzero,hone,htwo,hiReg,hl,hreal,hi,hm,rowStartAfter,hz]
  · apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,maskProgram,naturalOperation,hpc,hs,hn,hbase,
      hmarker,hzero,hone,htwo,hiReg,hl,hreal,hi,hm,rowStartAfter,hz]

theorem row_start_ready (s : MachineState maskProgram) (n base marker i leader : ℕ)
    (h : RowReady s n base marker i leader) :
    ColumnReady (rowStartAfter s marker i) n base i 0 (nextLeader s.memory marker i leader) := by
  rcases h with ⟨hpc,hs,hn,hbase,hmarker,hzero,hone,htwo,hiReg,hl,hreal⟩
  constructor <;> by_cases hm : realValue (s.memory (marker+i))=0 <;>
    simp [rowStartAfter,nextLeader,hm,Fin.ext_iff,maskProgram,hs,hn,hbase,hzero,hone,htwo,hiReg,hl,hreal]

@[expose] def rowExitAfter (s : MachineState maskProgram) (i : ℕ) : MachineState maskProgram :=
  { s with pc := 8,naturals := Function.update s.naturals 8 (i+1) }

theorem row_exit_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n i : ℕ)
    (hpc : s.pc=15) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hcol : s.naturals 10=n)
    (hi : s.naturals 8=i) (hone : s.naturals 6=1) :
    runFrom maskProgram A tape s 2=rowExitAfter s i := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,maskProgram,naturalOperation,hpc,hs,hn,hcol,hi,hone,rowExitAfter]

@[expose] noncomputable def rowAfter (s : MachineState maskProgram)
    (n base marker i leader : ℕ) : MachineState maskProgram :=
  rowExitAfter
    (columnsAfter (rowStartAfter s marker i) n base i 0 (nextLeader s.memory marker i leader) n) i

theorem row_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n base marker i leader : ℕ)
    (h : RowReady s n base marker i leader) (hi : i < n) :
    runFrom maskProgram A tape s (10*n+8)=rowAfter s n base marker i leader := by
  let t := rowStartAfter s marker i
  let l := nextLeader s.memory marker i leader
  let z := columnsAfter t n base i 0 l n
  have ht : ColumnReady t n base i 0 l := row_start_ready s n base marker i leader h
  have hz : ColumnReady z n base i n l := by
    simpa only [Nat.zero_add] using columnsAfter_ready t n base i 0 l n ht
  have hstart : runFrom maskProgram A tape s 6=t := row_start_steps A tape s n base marker i leader h hi
  have hcols : runFrom maskProgram A tape t (10*n)=z := columns_steps A tape t n base i 0 l n ht (by omega)
  have hexit : runFrom maskProgram A tape z 2=rowExitAfter z i :=
    row_exit_steps A tape z n i hz.pc hz.status hz.order hz.column hz.row hz.one
  have hsplit : runFrom maskProgram A tape s (10*n+8)=
      runFrom maskProgram A tape (runFrom maskProgram A tape (runFrom maskProgram A tape s 6) (10*n)) 2 := by
    rw [← MultiplyVM.runFrom_add,← MultiplyVM.runFrom_add]
    congr 1
    omega
  rw [hsplit,hstart,hcols,hexit]
  rfl

theorem rowAfter_ready (s : MachineState maskProgram) (n base marker i leader : ℕ)
    (h : RowReady s n base marker i leader) :
    RowReady (rowAfter s n base marker i leader) n base marker (i+1)
      (nextLeader s.memory marker i leader) := by
  let t := rowStartAfter s marker i
  let l := nextLeader s.memory marker i leader
  let z := columnsAfter t n base i 0 l n
  have hz : ColumnReady z n base i n l := by
    simpa only [Nat.zero_add] using columnsAfter_ready t n base i 0 l n
      (row_start_ready s n base marker i leader h)
  have hmark : z.naturals 4=marker := by
    dsimp only [z]
    rw [columnsAfter_natural t n base i 0 l n 4 (by decide) (by decide)]
    dsimp [t,rowStartAfter]
    split_ifs <;> simp [Fin.ext_iff,maskProgram,h.markerBase]
  change RowReady (rowExitAfter z i) n base marker (i+1) l
  constructor <;> simp [rowExitAfter,Fin.ext_iff,maskProgram,hz.status,hz.order,hz.matrixBase,
    hmark,hz.zero,hz.one,hz.two,hz.leader,hz.realZero]

end SchurFormal.MaskVM

namespace SchurFormal.MaskVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

theorem columnAfter_memory_outside (s : MachineState maskProgram) (n base i j leader addr : ℕ)
    (hre : addr≠MultiplyVM.address base n i j) (him : addr≠MultiplyVM.address base n i j+1) :
    (columnAfter s n base i j leader).memory addr=s.memory addr := by
  by_cases hm : j < leader <;> simp [columnAfter,hm,Function.update_apply,hre,him]

theorem columnAfter_entry_self (s : MachineState maskProgram) (n base i j leader : ℕ) :
    MultiplyVM.memoryComplex (columnAfter s n base i j leader).memory base n i j=
      if j < leader then 0 else MultiplyVM.memoryComplex s.memory base n i j := by
  have he : MultiplyVM.address base n i j≠MultiplyVM.address base n i j+1 := by omega
  by_cases hm : j < leader
  · apply Complex.ext <;>
      simp [columnAfter,hm,MultiplyVM.memoryComplex,Function.update_apply,he,Ne.symm he,realValue,floatZero]
  · simp [columnAfter,hm]

theorem columnAfter_entry_other (s : MachineState maskProgram) (n base i j leader u v : ℕ)
    (hj : j < n) (hv : v < n) (hne : (u,v)≠(i,j)) :
    MultiplyVM.memoryComplex (columnAfter s n base i j leader).memory base n u v=
      MultiplyVM.memoryComplex s.memory base n u v := by
  have hsep (e e' : ℕ) (he : e < 2) (he' : e' < 2)
      (h : MultiplyVM.address base n u v+e=MultiplyVM.address base n i j+e') : False := by
    obtain ⟨hui,hvj,hee⟩ := MultiplyVM.address_component_injective hv hj he he' h
    exact hne (by simp [hui,hvj])
  have hr0 : MultiplyVM.address base n u v≠MultiplyVM.address base n i j := by
    intro h; exact hsep 0 0 (by omega) (by omega) (by simpa using h)
  have hr1 : MultiplyVM.address base n u v≠MultiplyVM.address base n i j+1 := by
    intro h; exact hsep 0 1 (by omega) (by omega) (by simpa using h)
  have hi0 : MultiplyVM.address base n u v+1≠MultiplyVM.address base n i j := by
    intro h; exact hsep 1 0 (by omega) (by omega) (by simpa using h)
  have hi1 : MultiplyVM.address base n u v+1≠MultiplyVM.address base n i j+1 := by
    intro h; exact hsep 1 1 (by omega) (by omega) h
  apply Complex.ext <;>
    simp only [MultiplyVM.memoryComplex,
      columnAfter_memory_outside s n base i j leader _ hr0 hr1,
      columnAfter_memory_outside s n base i j leader _ hi0 hi1]

theorem columnAfter_entry (s : MachineState maskProgram) (n base i j leader u v : ℕ)
    (hj : j < n) (hv : v < n) :
    MultiplyVM.memoryComplex (columnAfter s n base i j leader).memory base n u v=
      if u=i ∧ v=j ∧ j < leader then 0 else MultiplyVM.memoryComplex s.memory base n u v := by
  by_cases he : (u,v)=(i,j)
  · have hu : u=i := congrArg Prod.fst he
    have hv' : v=j := congrArg Prod.snd he
    subst u
    subst v
    simpa using columnAfter_entry_self s n base i j leader
  · have hn : ¬(u=i ∧ v=j ∧ j < leader) := by
      intro h; exact he (by simp [h.1,h.2.1])
    rw [ite_eq_right hn]
    exact columnAfter_entry_other s n base i j leader u v hj hv he

theorem columnsAfter_entries (s : MachineState maskProgram) (n base i j leader k u v : ℕ)
    (hj : j+k ≤ n) (hv : v < n) :
    MultiplyVM.memoryComplex (columnsAfter s n base i j leader k).memory base n u v=
      if u=i ∧ j ≤ v ∧ v < j+k ∧ v < leader then 0
      else MultiplyVM.memoryComplex s.memory base n u v := by
  induction k generalizing s j with
  | zero => rw [columnsAfter,ite_eq_right (by omega)]
  | succ k ih =>
    rw [columnsAfter,ih _ (j+1) (by omega)]
    by_cases ht : u=i ∧ j+1 ≤ v ∧ v < j+1+k ∧ v < leader
    · rw [ite_eq_left ht,ite_eq_left (by omega)]
    · rw [ite_eq_right ht,columnAfter_entry _ n base i j leader u v (by omega) hv]
      have he : (u=i ∧ v=j ∧ j < leader) ↔
          (u=i ∧ j ≤ v ∧ v < j+(k+1) ∧ v < leader) := by omega
      simp only [he]

end SchurFormal.MaskVM

namespace SchurFormal.MaskVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def rowsAfter (s : MachineState maskProgram) (n base marker i leader : ℕ) :
    ℕ→MachineState maskProgram
  | 0 => s
  | k+1 => rowsAfter (rowAfter s n base marker i leader) n base marker (i+1)
      (nextLeader s.memory marker i leader) k

theorem rowsAfter_ready (s : MachineState maskProgram) (n base marker i leader k : ℕ)
    (h : RowReady s n base marker i leader) :
    ∃ last,RowReady (rowsAfter s n base marker i leader k) n base marker (i+k) last := by
  induction k generalizing s i leader with
  | zero => exact ⟨leader,by simpa only [rowsAfter,Nat.add_zero] using h⟩
  | succ k ih =>
    obtain ⟨last,ht⟩ := ih (rowAfter s n base marker i leader) (i+1)
      (nextLeader s.memory marker i leader) (rowAfter_ready s n base marker i leader h)
    exact ⟨last,by simpa only [rowsAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht⟩

theorem rows_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n base marker i leader k : ℕ)
    (h : RowReady s n base marker i leader) (hi : i+k ≤ n) :
    runFrom maskProgram A tape s ((10*n+8)*k)=rowsAfter s n base marker i leader k := by
  induction k generalizing s i leader with
  | zero => rfl
  | succ k ih =>
    rw [show (10*n+8)*(k+1)=(10*n+8)+(10*n+8)*k by ring,MultiplyVM.runFrom_add,
      row_steps A tape s n base marker i leader h (by omega)]
    exact ih (rowAfter s n base marker i leader) (i+1)
      (nextLeader s.memory marker i leader) (rowAfter_ready s n base marker i leader h) (by omega)

@[expose] def setupAfter (s : MachineState maskProgram) : MachineState maskProgram :=
  { s with
    pc := 8
    reals := Function.update s.reals 0 floatZero
    naturals := Function.update (Function.update (Function.update
      (Function.update (Function.update s.naturals 5 0) 6 1) 7 2) 8 0) 9 0 }

set_option maxRecDepth 65536 in
theorem setup_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hb : s.precision=some b) :
    runFrom maskProgram A tape s 6=setupAfter s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,maskProgram,naturalOperation,hpc,hs,hb,setupAfter,roundBits]

theorem setup_ready (s : MachineState maskProgram) (n base marker : ℕ)
    (hs : s.status=.running) (hn : s.naturals 0=n)
    (hbase : s.naturals 3=base) (hmarker : s.naturals 4=marker) :
    RowReady (setupAfter s) n base marker 0 0 := by
  constructor <;> simp [setupAfter,Fin.ext_iff,maskProgram,hs,hn,hbase,hmarker]

@[expose] def returnAfter (s : MachineState maskProgram) : MachineState maskProgram := {s with pc := 50}

theorem return_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n base marker last : ℕ)
    (h : RowReady s n base marker n last) :
    runFrom maskProgram A tape s 1=returnAfter s := by
  simp [runFrom,transition,maskProgram,h.pc,h.status,h.order,h.row,returnAfter]

@[expose] noncomputable def maskAfter (s : MachineState maskProgram) (n base marker : ℕ) :
    MachineState maskProgram := returnAfter (rowsAfter (setupAfter s) n base marker 0 0 n)

theorem mask_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (b n base marker : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hb : s.precision=some b)
    (hn : s.naturals 0=n) (hbase : s.naturals 3=base) (hmarker : s.naturals 4=marker) :
    runFrom maskProgram A tape s ((10*n+8)*n+7)=maskAfter s n base marker := by
  have ht := setup_ready s n base marker hs hn hbase hmarker
  have hstart := setup_steps A tape s b hpc hs hb
  have hrows := rows_steps A tape (setupAfter s) n base marker 0 0 n ht (by omega)
  obtain ⟨last,hLast⟩ := rowsAfter_ready (setupAfter s) n base marker 0 0 n ht
  have hEnd : RowReady (rowsAfter (setupAfter s) n base marker 0 0 n) n base marker n last := by
    simpa only [Nat.zero_add] using hLast
  have hret := return_steps A tape _ n base marker last hEnd
  have hsplit : runFrom maskProgram A tape s ((10*n+8)*n+7)=
      runFrom maskProgram A tape (runFrom maskProgram A tape
        (runFrom maskProgram A tape s 6) ((10*n+8)*n)) 1 := by
    rw [← MultiplyVM.runFrom_add,← MultiplyVM.runFrom_add]
    congr 1
    omega
  rw [hsplit,hstart,hrows,hret]
  rfl
end SchurFormal.MaskVM

namespace SchurFormal.MaskVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

theorem rowAfter_frame (s : MachineState maskProgram) (n base marker i leader : ℕ) :
    (rowAfter s n base marker i leader).precision=s.precision ∧
      (rowAfter s n base marker i leader).usedBits=s.usedBits ∧
      (rowAfter s n base marker i leader).status=s.status := by
  have h := columnsAfter_frame (rowStartAfter s marker i) n base i 0
    (nextLeader s.memory marker i leader) n
  exact ⟨h.2.1,h.2.2.1,h.2.2.2⟩

theorem rowsAfter_frame (s : MachineState maskProgram) (n base marker i leader k : ℕ) :
    (rowsAfter s n base marker i leader k).precision=s.precision ∧
      (rowsAfter s n base marker i leader k).usedBits=s.usedBits ∧
      (rowsAfter s n base marker i leader k).status=s.status := by
  induction k generalizing s i leader with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have ht := ih (rowAfter s n base marker i leader) (i+1) (nextLeader s.memory marker i leader)
    have hr := rowAfter_frame s n base marker i leader
    exact ⟨ht.1.trans hr.1,ht.2.1.trans hr.2.1,ht.2.2.trans hr.2.2⟩

theorem maskAfter_frame (s : MachineState maskProgram) (n base marker : ℕ) :
    (maskAfter s n base marker).pc=50 ∧
      (maskAfter s n base marker).precision=s.precision ∧
      (maskAfter s n base marker).usedBits=s.usedBits ∧
      (maskAfter s n base marker).status=s.status := by
  have h := rowsAfter_frame (setupAfter s) n base marker 0 0 n
  exact ⟨rfl,h.1,h.2.1,h.2.2⟩

theorem mask_prefix_avoids_return {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (b n base marker : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hb : s.precision=some b)
    (hn : s.naturals 0=n) (hbase : s.naturals 3=base) (hmarker : s.naturals 4=marker) :
    ∀ i < (10*n+8)*n+7,(runFrom maskProgram A tape s i).pc≠50 := by
  have hRun := mask_steps A tape s b n base marker hpc hs hb hn hbase hmarker
  have hStatus : (runFrom maskProgram A tape s ((10*n+8)*n+7)).status=.running := by
    rw [hRun,(maskAfter_frame s n base marker).2.2.2]
    exact hs
  exact runFrom_prefix_avoids_halt A tape s _ hStatus 50 3 rfl
end SchurFormal.MaskVM
