module

public import Schur.HouseholderApply
public import Schur.ExecutionComposition
public import Schur.InputIrrelevance

public section
namespace SchurFormal.QRAxpyVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def axpyProgram : Program where
  extraLabels := 40
  realRegisters := 14
  extraNaturals := 13
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .natural 10 0 1
    | 1 => .natural 11 0 2
    | 2 => .natural 12 1 3
    | 3 => .naturalLess 10 3 4 40
    | 4 => .naturalArithmetic .mul 13 10 5 5
    | 5 => .naturalArithmetic .add 13 4 13 6
    | 6 => .load 2 13 7
    | 7 => .naturalArithmetic .add 13 13 12 8
    | 8 => .load 3 13 9
    | 9 => .naturalArithmetic .mul 14 10 7 10
    | 10 => .naturalArithmetic .add 14 6 14 11
    | 11 => .load 4 14 12
    | 12 => .naturalArithmetic .add 14 14 12 13
    | 13 => .load 5 14 14
    | 14 => .arithmetic .mul 6 2 0 15
    | 15 => .arithmetic .mul 7 3 1 16
    | 16 => .arithmetic .mul 8 2 1 17
    | 17 => .arithmetic .mul 9 3 0 18
    | 18 => .arithmetic .sub 10 6 7 19
    | 19 => .arithmetic .add 11 8 9 20
    | 20 => .arithmetic .sub 12 4 10 21
    | 21 => .arithmetic .sub 13 5 11 22
    | 22 => .naturalArithmetic .mul 15 10 9 23
    | 23 => .naturalArithmetic .add 15 8 15 24
    | 24 => .store 15 12 25
    | 25 => .naturalArithmetic .add 15 15 12 26
    | 26 => .store 15 13 27
    | 27 => .naturalArithmetic .add 10 10 12 3
    | _ => .halt 0

instance axpyProgram_reals : NeZero axpyProgram.realRegisters := ⟨by decide⟩
instance axpyProgram_literals : NeZero axpyProgram.literals := ⟨by decide⟩

theorem axpy_state_ext {s t : MachineState axpyProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def axpyComplexAt (memory : ℕ → BinaryFloat) (base stride i : ℕ) : ℂ :=
  ⟨realValue (memory (base+stride*i)),realValue (memory (base+stride*i+1))⟩

structure AxpyReady (s : MachineState axpyProgram)
    (b width wb ws yb ys ob os i : ℕ) : Prop where
  pc : s.pc=3
  status : s.status=.running
  precision : s.precision=some b
  width : s.naturals 3=width
  wbase : s.naturals 4=wb
  wstride : s.naturals 5=ws
  ybase : s.naturals 6=yb
  ystride : s.naturals 7=ys
  obase : s.naturals 8=ob
  ostride : s.naturals 9=os
  index : s.naturals 10=i
  zero : s.naturals 11=0
  one : s.naturals 12=1

@[expose] noncomputable def axpyIteration (s : MachineState axpyProgram)
    (b wb ws yb ys ob os i : ℕ) : MachineState axpyProgram :=
  let wr := s.memory (wb+ws*i)
  let wi := s.memory (wb+ws*i+1)
  let yr := s.memory (yb+ys*i)
  let yi := s.memory (yb+ys*i+1)
  let p := roundBits b (realValue wr*realValue (s.reals 0))
  let q := roundBits b (realValue wi*realValue (s.reals 1))
  let r := roundBits b (realValue wr*realValue (s.reals 1))
  let t := roundBits b (realValue wi*realValue (s.reals 0))
  let pr := roundBits b (realValue p-realValue q)
  let pi := roundBits b (realValue r+realValue t)
  let zr := roundBits b (realValue yr-realValue pr)
  let zi := roundBits b (realValue yi-realValue pi)
  let r2 := Function.update s.reals 2 wr
  let r3 := Function.update r2 3 wi
  let r4 := Function.update r3 4 yr
  let r5 := Function.update r4 5 yi
  let r6 := Function.update r5 6 p
  let r7 := Function.update r6 7 q
  let r8 := Function.update r7 8 r
  let r9 := Function.update r8 9 t
  let r10 := Function.update r9 10 pr
  let r11 := Function.update r10 11 pi
  let r12 := Function.update r11 12 zr
  let r13 := Function.update r12 13 zi
  let nn := Function.update (Function.update (Function.update
    (Function.update s.naturals 13 (wb+ws*i+1)) 14 (yb+ys*i+1)) 15 (ob+os*i+1)) 10 (i+1)
  { s with
    pc := 3
    reals := r13
    naturals := nn
    memory := Function.update (Function.update s.memory (ob+os*i) zr) (ob+os*i+1) zi }

theorem axpy_iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os i : ℕ)
    (h : AxpyReady s b width wb ws yb ys ob os i) (hi : i<width) :
    runFrom axpyProgram A tape s 25=axpyIteration s b wb ws yb ys ob os i := by
  apply axpy_state_ext
  all_goals simp [runFrom,transition,axpyProgram,axpyIteration,h.pc,h.status,h.precision,
    h.width,h.wbase,h.wstride,h.ybase,h.ystride,h.obase,h.ostride,h.index,h.zero,h.one,
    hi,realOperation,naturalOperation,Nat.mul_comm,Nat.add_assoc]

theorem axpy_iteration_ready (s : MachineState axpyProgram)
    (b width wb ws yb ys ob os i : ℕ)
    (h : AxpyReady s b width wb ws yb ys ob os i) :
    AxpyReady (axpyIteration s b wb ws yb ys ob os i) b width wb ws yb ys ob os (i+1) := by
  constructor <;> simp [axpyIteration,axpyProgram,h.status,h.precision,h.width,h.wbase,
    h.wstride,h.ybase,h.ystride,h.obase,h.ostride,h.zero,h.one]

theorem axpy_iteration_value (s : MachineState axpyProgram)
    (b wb ws yb ys ob os i : ℕ) :
    axpyComplexAt (axpyIteration s b wb ws yb ys ob os i).memory ob os i =
      roundComplex b (axpyComplexAt s.memory yb ys i -
        roundComplexMul b (axpyComplexAt s.memory wb ws i)
          (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)) := by
  apply Complex.ext <;>
    simp [axpyIteration,axpyComplexAt,roundComplexMul,roundComplex,sub_eq_add_neg]

@[expose] def axpyInitialize (s : MachineState axpyProgram) : MachineState axpyProgram :=
  {s with pc:=3,naturals:=
    Function.update (Function.update (Function.update s.naturals 10 0) 11 0) 12 1}

theorem axpy_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom axpyProgram A tape s 3=axpyInitialize s := by
  apply axpy_state_ext
  all_goals simp [runFrom,transition,axpyProgram,axpyInitialize,hpc,hs]

theorem axpy_initialize_ready (s : MachineState axpyProgram)
    (b width wb ws yb ys ob os : ℕ) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hwb : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hyb : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hob : s.naturals 8=ob) (hos : s.naturals 9=os) :
    AxpyReady (axpyInitialize s) b width wb ws yb ys ob os 0 := by
  constructor <;> simp [axpyInitialize,axpyProgram,hs,hp,hw,hwb,hws,hyb,hys,hob,hos]

end SchurFormal.QRAxpyVM
