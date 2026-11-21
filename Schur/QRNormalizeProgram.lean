module

public import Schur.QRRealDivProgram
public import Schur.InputIrrelevance

public section
namespace SchurFormal.QRNormalizeVM
open SchurFormal.Operational
open SchurFormal.QRRealDivVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def normalizeProgram : Program where
  extraLabels := 23
  realRegisters := 6
  extraNaturals := 9
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .natural 6 0 1
    | 1 => .natural 7 1 2
    | 2 => .natural 8 2 3
    | 3 => .natural 9 0 4
    | 4 => .literal 3 0 5
    | 5 => .equal 2 3 22 6
    | 6 => .naturalLess 6 3 7 23
    | 7 => .naturalArithmetic .mul 10 6 8 8
    | 8 => .naturalArithmetic .add 10 4 10 9
    | 9 => .load 0 10 10
    | 10 => .naturalArithmetic .add 10 10 7 11
    | 11 => .load 1 10 12
    | 12 => .arithmetic .div 4 0 2 13
    | 13 => .arithmetic .div 5 1 2 14
    | 14 => .naturalArithmetic .mul 11 6 8 15
    | 15 => .naturalArithmetic .add 11 5 11 16
    | 16 => .store 11 4 17
    | 17 => .naturalArithmetic .add 11 11 7 18
    | 18 => .store 11 5 19
    | 19 => .naturalArithmetic .add 6 6 7 6
    | 22 => .natural 9 1 23
    | _ => .halt 0

instance normalizeProgram_reals : NeZero normalizeProgram.realRegisters := ⟨by decide⟩
instance normalizeProgram_literals : NeZero normalizeProgram.literals := ⟨by decide⟩

theorem normalize_state_ext {s t : MachineState normalizeProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def normalizeComplexAt (memory : ℕ → BinaryFloat) (base i : ℕ) : ℂ :=
  ⟨realValue (memory (base+2*i)),realValue (memory (base+2*i+1))⟩

structure NormalizeReady (s : MachineState normalizeProgram)
    (b width src dst i : ℕ) (d : ℝ) : Prop where
  pc : s.pc=6
  status : s.status=.running
  precision : s.precision=some b
  width : s.naturals 3=width
  src : s.naturals 4=src
  dst : s.naturals 5=dst
  index : s.naturals 6=i
  one : s.naturals 7=1
  two : s.naturals 8=2
  flag : s.naturals 9=0
  denominator : realValue (s.reals 2)=d

@[expose] noncomputable def normalizeIteration (s : MachineState normalizeProgram)
    (b src dst i : ℕ) : MachineState normalizeProgram :=
  let xr := s.memory (src+2*i)
  let xi := s.memory (src+2*i+1)
  let yr := roundBits b (realValue xr/realValue (s.reals 2))
  let yi := roundBits b (realValue xi/realValue (s.reals 2))
  let rr := Function.update (Function.update (Function.update
    (Function.update s.reals 0 xr) 1 xi) 4 yr) 5 yi
  let nn := Function.update (Function.update (Function.update s.naturals
    10 (src+2*i+1)) 11 (dst+2*i+1)) 6 (i+1)
  {s with
    pc := 6
    reals := rr
    naturals := nn
    memory := Function.update (Function.update s.memory (dst+2*i) yr) (dst+2*i+1) yi}

theorem normalize_iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width src dst i : ℕ) (d : ℝ)
    (h : NormalizeReady s b width src dst i d) (hi : i<width) (hd : d≠0) :
    runFrom normalizeProgram A tape s 14=normalizeIteration s b src dst i := by
  have hden : realValue (s.reals 2)≠0 := by rw [h.denominator]; exact hd
  apply normalize_state_ext
  all_goals simp [runFrom,transition,normalizeProgram,normalizeIteration,h.pc,h.status,h.precision,
    h.width,h.src,h.dst,h.index,h.one,h.two,hi,hden,realOperation,naturalOperation,Nat.mul_comm,Nat.add_assoc]

theorem normalize_iteration_ready (s : MachineState normalizeProgram)
    (b width src dst i : ℕ) (d : ℝ) (h : NormalizeReady s b width src dst i d) :
    NormalizeReady (normalizeIteration s b src dst i) b width src dst (i+1) d := by
  constructor <;> simp [normalizeIteration,normalizeProgram,h.status,h.precision,h.width,
    h.src,h.dst,h.one,h.two,h.flag,h.denominator]

theorem normalize_iteration_value (s : MachineState normalizeProgram) (b src dst i : ℕ) :
    normalizeComplexAt (normalizeIteration s b src dst i).memory dst i =
      roundComplex b (normalizeComplexAt s.memory src i/(realValue (s.reals 2) : ℂ)) := by
  rw [roundComplex_div_real_components]
  apply Complex.ext <;> simp [normalizeIteration,normalizeComplexAt,qrRoundReal]

@[expose] noncomputable def normalizeInitialize (s : MachineState normalizeProgram) (b : ℕ) :
    MachineState normalizeProgram :=
  let nn := Function.update (Function.update (Function.update
    (Function.update s.naturals 6 0) 7 1) 8 2) 9 0
  {s with pc:=6,naturals:=nn,reals:=Function.update s.reals 3 (roundBits b 0)}

theorem normalize_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hd : realValue (s.reals 2)≠0) :
    runFrom normalizeProgram A tape s 6=normalizeInitialize s b := by
  have hz : realValue (roundBits b 0)=0 := by simp [roundBits,realValue,floatZero]
  apply normalize_state_ext
  all_goals simp [runFrom,transition,normalizeProgram,normalizeInitialize,hpc,hs,hp,hz,hd]

theorem normalize_initialize_ready (s : MachineState normalizeProgram)
    (b width src dst : ℕ) (d : ℝ)
    (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src) (hdst : s.naturals 5=dst)
    (hd : realValue (s.reals 2)=d) :
    NormalizeReady (normalizeInitialize s b) b width src dst 0 d := by
  constructor <;> simp [normalizeInitialize,normalizeProgram,hs,hp,hw,hsrc,hdst,hd]

@[expose] noncomputable def normalizeRejected (s : MachineState normalizeProgram) (b : ℕ) :
    MachineState normalizeProgram :=
  { normalizeInitialize s b with
    pc := 23
    naturals := Function.update (normalizeInitialize s b).naturals 9 1 }

theorem normalize_rejected_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hd : realValue (s.reals 2)=0) :
    runFrom normalizeProgram A tape s 7=normalizeRejected s b := by
  have hz : realValue (roundBits b 0)=0 := by simp [roundBits,realValue,floatZero]
  apply normalize_state_ext
  all_goals simp [runFrom,transition,normalizeProgram,normalizeInitialize,normalizeRejected,hpc,hs,hp,hz,hd]

end SchurFormal.QRNormalizeVM
