module
public import Schur.InitialShiftProgram
public section
namespace SchurFormal.InitialShiftVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def initialized (s : MachineState shiftProgram) (b : ℕ) :
    MachineState shiftProgram :=
  {s with
    pc := 6
    reals := Function.update s.reals 1 (roundBits b 0)
    naturals := Function.update (Function.update (Function.update (Function.update
      (Function.update s.naturals 7 0) 8 1) 9 2) 10 0) 11 0}

theorem initialize_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState shiftProgram) (b : ℕ) (hpc : s.pc=0) (hs : s.status=.running)
    (hp : s.precision=some b) : runFrom shiftProgram A tape s 6=initialized s b := by
  apply state_ext
  all_goals simp [runFrom,transition,shiftProgram,hpc,hs,hp,initialized]

theorem entryAfter_ready (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool)
    (src out i j : ℕ) (h : ShiftReady s b m horizontal src out i j) :
    ShiftReady (entryAfter s b m horizontal src out i j) b m horizontal src out i (j+1) := by
  constructor <;> simp [entryAfter,Function.update_apply,Fin.ext_iff,
    h.status,h.precision,h.order,h.horizontal,h.source,h.destination,h.zero,h.one,h.two,
    h.row,h.realZero]

@[expose] noncomputable def columnsAfter (b m : ℕ) (horizontal : Bool)
    (src out : ℕ) : ℕ→ℕ→MachineState shiftProgram→MachineState shiftProgram
  | _,0,s => s
  | j,k+1,s => columnsAfter b m horizontal src out (j+1) k
      (entryAfter s b m horizontal src out (s.naturals 10) j)

theorem columns_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (b m : ℕ) (horizontal : Bool) (src out i j fuel : ℕ) (s : MachineState shiftProgram)
    (h : ShiftReady s b m horizontal src out i j) (hfit : j+fuel ≤ m) :
    runFrom shiftProgram A tape s (19*fuel)=columnsAfter b m horizontal src out j fuel s ∧
      ShiftReady (columnsAfter b m horizontal src out j fuel s)
        b m horizontal src out i (j+fuel) := by
  induction fuel generalizing s j with
  | zero => exact ⟨rfl,by simpa only [columnsAfter,Nat.add_zero] using h⟩
  | succ fuel ih =>
    have hj : j < m := by omega
    have he := entry_steps A tape s b m horizontal src out i j h hj
    have hnext := entryAfter_ready s b m horizontal src out i j h
    have htail := ih (j+1) (entryAfter s b m horizontal src out i j) hnext (by omega)
    constructor
    · rw [show 19*(fuel+1)=19+19*fuel by omega,runFrom_add,he,htail.1]
      simpa only [columnsAfter,h.row]
    · simpa only [columnsAfter,h.row,show j+1+fuel=j+(fuel+1) by omega] using htail.2

@[expose] def rowAdvance (s : MachineState shiftProgram) : MachineState shiftProgram :=
  {s with
    pc := 6
    naturals := Function.update (Function.update s.naturals 10 (s.naturals 10+1)) 11 0}

@[expose] def RowReady (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool)
    (src out i : ℕ) : Prop :=
  s.pc=6 ∧ ShiftReady {s with pc:=7} b m horizontal src out i 0

theorem initialized_ready (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool)
    (src out : ℕ) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=m) (hh : s.naturals 4=if horizontal then 1 else 0)
    (hsrc : s.naturals 5=src) (hout : s.naturals 6=out) :
    RowReady (initialized s b) b m horizontal src out 0 := by
  refine ⟨rfl,?_⟩
  constructor <;> simp [initialized,Function.update_apply,Fin.ext_iff,
    hs,hp,hm,hh,hsrc,hout,roundBits,realValue,floatZero]

theorem row_guard_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool) (src out i : ℕ)
    (h : RowReady s b m horizontal src out i) (hi : i < m) :
    runFrom shiftProgram A tape s 1={s with pc:=7} := by
  have hcmp : s.naturals 10 < s.naturals 3 := by rw [h.2.row,h.2.order];exact hi
  have hs : s.status=.running := h.2.status
  simp [runFrom,transition,shiftProgram,h.1,hs,hcmp]

theorem row_finish_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool) (src out i : ℕ)
    (h : ShiftReady s b m horizontal src out i m) :
    runFrom shiftProgram A tape s 3=rowAdvance s := by
  apply state_ext
  all_goals simp [runFrom,transition,shiftProgram,h.pc,h.status,h.order,h.col,
    h.one,h.zero,rowAdvance,naturalOperation]

theorem rowAdvance_ready (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool)
    (src out i : ℕ) (h : ShiftReady s b m horizontal src out i m) :
    RowReady (rowAdvance s) b m horizontal src out (i+1) := by
  refine ⟨rfl,?_⟩
  constructor <;> simp [rowAdvance,Function.update_apply,Fin.ext_iff,h.status,
    h.precision,h.order,h.horizontal,h.source,h.destination,h.zero,h.one,h.two,h.row,h.realZero]

@[expose] noncomputable def rowsAfter (b m : ℕ) (horizontal : Bool) (src out : ℕ) :
    ℕ→MachineState shiftProgram→MachineState shiftProgram
  | 0,s => s
  | k+1,s => rowsAfter b m horizontal src out k
      (rowAdvance (columnsAfter b m horizontal src out 0 m {s with pc:=7}))

theorem rows_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (b m : ℕ) (horizontal : Bool) (src out i fuel : ℕ) (s : MachineState shiftProgram)
    (h : RowReady s b m horizontal src out i) (hfit : i+fuel ≤ m) :
    runFrom shiftProgram A tape s ((19*m+4)*fuel)=rowsAfter b m horizontal src out fuel s ∧
      RowReady (rowsAfter b m horizontal src out fuel s) b m horizontal src out (i+fuel) := by
  induction fuel generalizing s i with
  | zero => exact ⟨rfl,by simpa only [rowsAfter,Nat.add_zero] using h⟩
  | succ fuel ih =>
    have hg := row_guard_steps A tape s b m horizontal src out i h (by omega)
    have hc := columns_steps A tape b m horizontal src out i 0 m {s with pc:=7} h.2 (by omega)
    let t := columnsAfter b m horizontal src out 0 m {s with pc:=7}
    have ht : ShiftReady t b m horizontal src out i m := by simpa only [Nat.zero_add] using hc.2
    have hf := row_finish_steps A tape t b m horizontal src out i ht
    have hn := rowAdvance_ready t b m horizontal src out i ht
    have htail := ih (i+1) (rowAdvance t) hn (by omega)
    have hrow : runFrom shiftProgram A tape s (19*m+4)=rowAdvance t := by
      rw [show 19*m+4=1+(19*m+3) by omega,runFrom_add,hg,runFrom_add,hc.1,hf]
    constructor
    · rw [show (19*m+4)*(fuel+1)=(19*m+4)+(19*m+4)*fuel by ring,
        runFrom_add,hrow,htail.1]
      rfl
    · simpa only [rowsAfter,show i+1+fuel=i+(fuel+1) by omega] using htail.2

theorem shift_entry_return {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool) (src out : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=m) (hh : s.naturals 4=if horizontal then 1 else 0)
    (hsrc : s.naturals 5=src) (hout : s.naturals 6=out) :
    runFrom shiftProgram A tape s (19*m*m+4*m+7)=
      {rowsAfter b m horizontal src out m (initialized s b) with pc:=34} := by
  have hinit := initialize_steps A tape s b hpc hs hp
  have hr := initialized_ready s b m horizontal src out hs hp hm hh hsrc hout
  obtain ⟨hrows,hready⟩ := rows_steps A tape b m horizontal src out 0 m (initialized s b)
    hr (by omega)
  let t := rowsAfter b m horizontal src out m (initialized s b)
  have hRow : t.naturals 10=m := by simpa only [Nat.zero_add] using hready.2.row
  have hFinal : runFrom shiftProgram A tape t 1={t with pc:=34} := by
    have hnot : ¬t.naturals 10 < t.naturals 3 := by rw [hRow,hready.2.order];omega
    have hs : t.status=.running := hready.2.status
    have hpc : t.pc=6 := hready.1
    simp [runFrom,transition,shiftProgram,hpc,hs,hnot]
  rw [show 19*m*m+4*m+7=6+((19*m+4)*m+1) by ring,
    runFrom_add,hinit,runFrom_add,hrows,hFinal]

#print axioms initialize_steps
#print axioms entryAfter_ready
#print axioms initialized_ready
#print axioms columns_steps
#print axioms row_guard_steps
#print axioms row_finish_steps
#print axioms rowAdvance_ready
#print axioms rows_steps
#print axioms shift_entry_return
end SchurFormal.InitialShiftVM
