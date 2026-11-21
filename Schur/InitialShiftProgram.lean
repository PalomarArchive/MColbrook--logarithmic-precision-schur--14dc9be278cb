module
public import Schur.InitialShift
public import Schur.ExecutionComposition
public import Mathlib.Tactic
public section
namespace SchurFormal.InitialShiftVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

@[expose] def shiftProgram : Program where
  realRegisters := 5
  extraNaturals := 11
  extraLabels := 34
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .natural 7 0 1
    | 1 => .natural 8 1 2
    | 2 => .natural 9 2 3
    | 3 => .natural 10 0 4
    | 4 => .natural 11 0 5
    | 5 => .literal 1 0 6
    | 6 => .naturalLess 10 3 7 34
    | 7 => .naturalLess 11 3 8 32
    | 8 => .naturalArithmetic .mul 12 10 3 9
    | 9 => .naturalArithmetic .add 12 12 11 10
    | 10 => .naturalArithmetic .mul 12 12 9 11
    | 11 => .naturalArithmetic .add 13 5 12 12
    | 12 => .load 4 13 13
    | 13 => .naturalArithmetic .add 13 13 8 14
    | 14 => .load 3 13 15
    | 15 => .naturalEqual 4 7 16 18
    | 16 => .arithmetic .add 2 4 1 17
    | 17 => .arithmetic .add 3 3 1 20
    | 18 => .arithmetic .add 2 3 1 19
    | 19 => .arithmetic .sub 3 1 4 20
    | 20 => .naturalEqual 10 11 21 22
    | 21 => .arithmetic .sub 2 2 0 23
    | 22 => .arithmetic .add 2 2 1 23
    | 23 => .arithmetic .add 3 3 1 24
    | 24 => .naturalArithmetic .add 13 6 12 25
    | 25 => .store 13 2 26
    | 26 => .naturalArithmetic .add 13 13 8 27
    | 27 => .store 13 3 28
    | 28 => .naturalArithmetic .add 11 11 8 7
    | 32 => .naturalArithmetic .add 10 10 8 33
    | 33 => .natural 11 0 6
    | _ => .halt 0

instance : NeZero shiftProgram.realRegisters := ⟨by decide⟩

@[simp] theorem shiftProgram_realRegisters : shiftProgram.realRegisters=5 := rfl
@[simp] theorem shiftProgram_extraNaturals : shiftProgram.extraNaturals=11 := rfl
@[simp] theorem shiftProgram_extraLabels : shiftProgram.extraLabels=34 := rfl

theorem state_ext {s t : MachineState shiftProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

structure ShiftReady (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool)
    (src out i j : ℕ) : Prop where
  pc : s.pc=7
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 3=m
  horizontal : s.naturals 4=if horizontal then 1 else 0
  source : s.naturals 5=src
  destination : s.naturals 6=out
  zero : s.naturals 7=0
  one : s.naturals 8=1
  two : s.naturals 9=2
  row : s.naturals 10=i
  col : s.naturals 11=j
  realZero : realValue (s.reals 1)=0

@[expose] noncomputable def shiftEntry (b m : ℕ) (horizontal : Bool)
    (src i j : ℕ) (memory : ℕ→BinaryFloat) (cut : BinaryFloat) : BinaryFloat × BinaryFloat :=
  let re := realValue (memory (src+2*(i*m+j)))
  let im := realValue (memory (src+2*(i*m+j)+1))
  let p := if horizontal then roundBits b im else roundBits b re
  let q := if horizontal then roundBits b (-re) else roundBits b im
  (roundBits b (realValue p-(if i=j then realValue cut else 0)),
    roundBits b (realValue q))

@[expose] noncomputable def entryAfter (s : MachineState shiftProgram) (b m : ℕ)
    (horizontal : Bool) (src out i j : ℕ) : MachineState shiftProgram :=
  let entry := shiftEntry b m horizontal src i j s.memory (s.reals 0)
  {s with
    pc := 7
    reals := Function.update (Function.update (Function.update s.reals 2 entry.1) 3 entry.2)
      4 (s.memory (src+2*(i*m+j)))
    naturals := Function.update (Function.update (Function.update s.naturals 12 (2*(i*m+j)))
      13 (out+2*(i*m+j)+1)) 11 (j+1)
    memory := Function.update (Function.update s.memory (out+2*(i*m+j)) entry.1)
      (out+2*(i*m+j)+1) entry.2}

theorem entry_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool) (src out i j : ℕ)
    (h : ShiftReady s b m horizontal src out i j) (hj : j < m) :
    runFrom shiftProgram A tape s 19=entryAfter s b m horizontal src out i j := by
  cases horizontal <;> by_cases hij : i=j
  all_goals apply state_ext
  all_goals simp [runFrom,transition,shiftProgram,h.pc,h.status,h.precision,h.order,
    h.horizontal,h.source,h.destination,h.zero,h.one,h.two,h.row,h.col,h.realZero,
    hj,hij,entryAfter,shiftEntry,realOperation,naturalOperation,Function.update_apply,
    Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  all_goals funext r
  all_goals change Fin 5 at r
  all_goals fin_cases r <;> simp [Function.update_apply]

#print axioms state_ext
#print axioms entry_steps
end SchurFormal.InitialShiftVM
