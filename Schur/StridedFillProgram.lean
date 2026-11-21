module
public import Schur.MatrixMultiplyProgram
public import Schur.ExecutionComposition
public section
namespace SchurFormal.StridedFillVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

@[expose] def stridedFillProgram : Program where
  extraLabels := 10
  realRegisters := 1
  extraNaturals := 6
  literals := 1
  constants := fun _ => 0
  code := fun pc => match pc.val with
    | 0 => .natural 6 1 1
    | 1 => .natural 7 0 2
    | 2 => .naturalLess 7 3 3 10
    | 3 => .naturalArithmetic .mul 8 5 7 4
    | 4 => .naturalArithmetic .add 8 8 4 5
    | 5 => .store 8 0 6
    | 6 => .naturalArithmetic .add 7 7 6 2
    | _ => .halt 4

instance stridedFillProgram_realRegisters_neZero : NeZero stridedFillProgram.realRegisters :=
  ⟨by change (1 : ℕ)≠0; decide⟩

structure Ready (s : MachineState stridedFillProgram) (count base stride i : ℕ) : Prop where
  pc : s.pc=2
  status : s.status=.running
  count : s.naturals 3=count
  base : s.naturals 4=base
  stride : s.naturals 5=stride
  one : s.naturals 6=1
  index : s.naturals 7=i

@[expose] def stepAfter (s : MachineState stridedFillProgram) (base stride i : ℕ) :
    MachineState stridedFillProgram :=
  {s with
    pc := 2
    naturals := Function.update (Function.update s.naturals 8 (base+stride*i)) 7 (i+1)
    memory := Function.update s.memory (base+stride*i) (s.reals 0)}

set_option maxRecDepth 65536 in
theorem step_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState stridedFillProgram) (count base stride i : ℕ)
    (h : Ready s count base stride i) (hi : i < count) :
    runFrom stridedFillProgram A tape s 5=stepAfter s base stride i := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,stridedFillProgram,naturalOperation,h.pc,h.status,h.count,
    h.base,h.stride,h.one,h.index,hi,stepAfter,Nat.add_comm]

theorem stepAfter_ready (s : MachineState stridedFillProgram) (count base stride i : ℕ)
    (h : Ready s count base stride i) :
    Ready (stepAfter s base stride i) count base stride (i+1) := by
  constructor <;> simp [stepAfter,Fin.ext_iff,stridedFillProgram,h.status,h.count,h.base,h.stride,h.one]

@[expose] def loopAfter (s : MachineState stridedFillProgram) (base stride i : ℕ) :
    ℕ→MachineState stridedFillProgram
  | 0 => s
  | k+1 => loopAfter (stepAfter s base stride i) base stride (i+1) k

theorem loopAfter_ready (s : MachineState stridedFillProgram) (count base stride i k : ℕ)
    (h : Ready s count base stride i) :
    Ready (loopAfter s base stride i k) count base stride (i+k) := by
  induction k generalizing s i with
  | zero => simpa only [loopAfter,Nat.add_zero] using h
  | succ k ih =>
    have ht := ih (stepAfter s base stride i) (i+1) (stepAfter_ready s count base stride i h)
    simpa only [loopAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem loop_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState stridedFillProgram) (count base stride i k : ℕ)
    (h : Ready s count base stride i) (hi : i+k ≤ count) :
    runFrom stridedFillProgram A tape s (5*k)=loopAfter s base stride i k := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    rw [show 5*(k+1)=5+5*k by omega,MultiplyVM.runFrom_add,
      step_steps A tape s count base stride i h (by omega)]
    exact ih (stepAfter s base stride i) (i+1) (stepAfter_ready s count base stride i h) (by omega)

@[expose] def setupAfter (s : MachineState stridedFillProgram) : MachineState stridedFillProgram :=
  {s with pc := 2,naturals := Function.update (Function.update s.naturals 6 1) 7 0}

theorem setup_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState stridedFillProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom stridedFillProgram A tape s 2=setupAfter s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,stridedFillProgram,hpc,hs,setupAfter]

theorem setup_ready (s : MachineState stridedFillProgram) (count base stride : ℕ)
    (hs : s.status=.running) (hc : s.naturals 3=count) (hb : s.naturals 4=base)
    (hstride : s.naturals 5=stride) :
    Ready (setupAfter s) count base stride 0 := by
  constructor <;> simp [setupAfter,Fin.ext_iff,stridedFillProgram,hs,hc,hb,hstride]

@[expose] def returnAfter (s : MachineState stridedFillProgram) : MachineState stridedFillProgram :=
  {s with pc := 10}

theorem return_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState stridedFillProgram) (count base stride : ℕ)
    (h : Ready s count base stride count) :
    runFrom stridedFillProgram A tape s 1=returnAfter s := by
  simp [runFrom,transition,stridedFillProgram,h.pc,h.status,h.count,h.index,returnAfter]

@[expose] def fillAfter (s : MachineState stridedFillProgram) (count base stride : ℕ) :
    MachineState stridedFillProgram := returnAfter (loopAfter (setupAfter s) base stride 0 count)

theorem fill_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState stridedFillProgram) (count base stride : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hc : s.naturals 3=count) (hb : s.naturals 4=base)
    (hstride : s.naturals 5=stride) :
    runFrom stridedFillProgram A tape s (5*count+3)=fillAfter s count base stride := by
  have ht := setup_ready s count base stride hs hc hb hstride
  have hstart := setup_steps A tape s hpc hs
  have hloop := loop_steps A tape (setupAfter s) count base stride 0 count ht (by omega)
  have hend : Ready (loopAfter (setupAfter s) base stride 0 count) count base stride count := by
    simpa only [Nat.zero_add] using loopAfter_ready (setupAfter s) count base stride 0 count ht
  have hret := return_steps A tape _ count base stride hend
  have hsplit : runFrom stridedFillProgram A tape s (5*count+3)=
      runFrom stridedFillProgram A tape
        (runFrom stridedFillProgram A tape (runFrom stridedFillProgram A tape s 2) (5*count)) 1 := by
    rw [← MultiplyVM.runFrom_add,← MultiplyVM.runFrom_add]
    congr 1
    omega
  rw [hsplit,hstart,hloop,hret]
  rfl

theorem loopAfter_memory (s : MachineState stridedFillProgram) (base stride i k addr : ℕ) :
    (loopAfter s base stride i k).memory addr=
      if ∃ j,i ≤ j ∧ j < i+k ∧ addr=base+stride*j then s.reals 0 else s.memory addr := by
  induction k generalizing s i with
  | zero =>
    rw [loopAfter,ite_eq_right (by rintro ⟨j,hlo,hhi,haddr⟩; omega)]
  | succ k ih =>
    rw [loopAfter,ih]
    by_cases ht : ∃ j,i+1 ≤ j ∧ j < i+1+k ∧ addr=base+stride*j
    · obtain ⟨j,hlo,hhi,haddr⟩ := ht
      rw [ite_eq_left ⟨j,hlo,hhi,haddr⟩,
        ite_eq_left (show ∃ j,i ≤ j ∧ j < i+(k+1) ∧ addr=base+stride*j from ⟨j,by omega,by omega,haddr⟩)]
      rfl
    · rw [ite_eq_right ht]
      simp only [stepAfter,Function.update_apply]
      by_cases he : addr=base+stride*i
      · rw [ite_eq_left he,ite_eq_left (show ∃ j,i ≤ j ∧ j < i+(k+1) ∧ addr=base+stride*j from ⟨i,le_rfl,by omega,he⟩)]
      · have hn : ¬∃ j,i ≤ j ∧ j < i+(k+1) ∧ addr=base+stride*j := by
          rintro ⟨j,hlo,hhi,haddr⟩
          by_cases hj : j=i
          · subst j
            exact he haddr
          · apply ht
            exact ⟨j,by omega,by omega,haddr⟩
        rw [ite_eq_right he,ite_eq_right hn]

theorem fillAfter_memory (s : MachineState stridedFillProgram) (count base stride addr : ℕ) :
    (fillAfter s count base stride).memory addr=
      if ∃ j,j < count ∧ addr=base+stride*j then s.reals 0 else s.memory addr := by
  simpa only [fillAfter,returnAfter,setupAfter,Nat.zero_le,true_and,Nat.zero_add] using
    loopAfter_memory (setupAfter s) base stride 0 count addr

theorem loopAfter_frame (s : MachineState stridedFillProgram) (base stride i k : ℕ) :
    (loopAfter s base stride i k).precision=s.precision ∧
      (loopAfter s base stride i k).usedBits=s.usedBits ∧
      (loopAfter s base stride i k).status=s.status := by
  induction k generalizing s i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih => exact ih (stepAfter s base stride i) (i+1)

theorem fillAfter_frame (s : MachineState stridedFillProgram) (count base stride : ℕ) :
    (fillAfter s count base stride).pc=10 ∧
      (fillAfter s count base stride).precision=s.precision ∧
      (fillAfter s count base stride).usedBits=s.usedBits ∧
      (fillAfter s count base stride).status=s.status := by
  have h := loopAfter_frame (setupAfter s) base stride 0 count
  exact ⟨rfl,h.1,h.2.1,h.2.2⟩

theorem fill_prefix_avoids_return {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState stridedFillProgram) (count base stride : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hc : s.naturals 3=count) (hb : s.naturals 4=base)
    (hstride : s.naturals 5=stride) :
    ∀ i < 5*count+3,(runFrom stridedFillProgram A tape s i).pc≠10 := by
  have hRun := fill_steps A tape s count base stride hpc hs hc hb hstride
  have hStatus : (runFrom stridedFillProgram A tape s (5*count+3)).status=.running := by
    rw [hRun,(fillAfter_frame s count base stride).2.2.2]
    exact hs
  exact runFrom_prefix_avoids_halt A tape s _ hStatus 10 4 rfl

theorem fill_program_memory {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState stridedFillProgram) (count base stride : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hc : s.naturals 3=count) (hb : s.naturals 4=base)
    (hstride : s.naturals 5=stride) :
    ∀ addr,(runFrom stridedFillProgram A tape s (5*count+3)).memory addr=
      if ∃ j,j < count ∧ addr=base+stride*j then s.reals 0 else s.memory addr := by
  rw [fill_steps A tape s count base stride hpc hs hc hb hstride]
  exact fillAfter_memory s count base stride
end SchurFormal.StridedFillVM
