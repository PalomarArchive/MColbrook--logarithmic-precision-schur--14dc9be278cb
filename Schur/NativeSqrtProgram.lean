module
public import Schur.NativeSqrtGeometry
public import Schur.ExecutionComposition
public section
namespace SchurFormal.NativeSqrt
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

@[expose] def sqrtProgram : Program where
  extraLabels := 14
  realRegisters := 0
  extraNaturals := 9
  literals := 0
  constants := Fin.elim0
  code pc := match pc.val with
    | 0 => .natural 8 0 1
    | 1 => .natural 9 1 2
    | 2 => .natural 10 2 3
    | 3 => .natural 4 0 4
    | 4 => .naturalArithmetic .add 5 3 9 5
    | 5 => .naturalArithmetic .sub 11 5 4 6
    | 6 => .naturalLess 9 11 7 14
    | 7 => .naturalArithmetic .add 6 4 5 8
    | 8 => .naturalArithmetic .div 6 6 10 9
    | 9 => .naturalArithmetic .mul 7 6 6 10
    | 10 => .naturalLess 7 3 11 12
    | 11 => .naturalArithmetic .add 4 6 8 13
    | 12 => .naturalArithmetic .add 5 6 8 13
    | 13 => .jump 5
    | _ => .halt 5

theorem sqrt_state_ext {s t : MachineState sqrtProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

structure SqrtReady (s : MachineState sqrtProgram) (u lo hi : ℕ) : Prop where
  pc : s.pc = 5
  status : s.status = .running
  argument : s.naturals 3 = u
  lower : s.naturals 4 = lo
  upper : s.naturals 5 = hi
  zero : s.naturals 8 = 0
  one : s.naturals 9 = 1
  two : s.naturals 10 = 2

@[expose] def sqrtInitialize (s : MachineState sqrtProgram) (u : ℕ) :
    MachineState sqrtProgram :=
  {s with pc := 5,naturals := Function.update (Function.update
    (Function.update (Function.update (Function.update s.naturals 8 0) 9 1) 10 2) 4 0) 5 (u+1)}

theorem sqrt_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hu : s.naturals 3 = u) :
    runFrom sqrtProgram A tape s 5 = sqrtInitialize s u := by
  apply sqrt_state_ext
  all_goals simp [runFrom,transition,sqrtProgram,naturalOperation,hpc,hs,hu,sqrtInitialize]

theorem sqrt_initialize_ready (s : MachineState sqrtProgram) (u : ℕ)
    (hs : s.status = .running) (hu : s.naturals 3 = u) :
    SqrtReady (sqrtInitialize s u) u 0 (u+1) := by
  constructor <;> simp [sqrtInitialize,hs,hu]

@[expose] def sqrtIteration (s : MachineState sqrtProgram) (u lo hi : ℕ) :
    MachineState sqrtProgram :=
  let mid := midpoint lo hi
  let ns := Function.update (Function.update (Function.update s.naturals
    11 (hi-lo)) 6 mid) 7 (mid^2)
  {s with pc := 5,naturals :=
    if mid^2 < u then Function.update ns 4 mid else Function.update ns 5 mid}

theorem sqrt_iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u lo hi : ℕ)
    (h : SqrtReady s u lo hi) (hgt : 1 < hi-lo) :
    runFrom sqrtProgram A tape s 8 = sqrtIteration s u lo hi := by
  by_cases hm : (midpoint lo hi)^2 < u
  all_goals simp only [midpoint,pow_two] at hm
  all_goals
    apply sqrt_state_ext
    all_goals simp [runFrom,transition,sqrtProgram,naturalOperation,
      h.pc,h.status,h.argument,h.lower,h.upper,h.zero,h.one,h.two,
      hgt,sqrtIteration,hm,midpoint,pow_two]

theorem sqrt_iteration_ready (s : MachineState sqrtProgram) (u lo hi : ℕ)
    (h : SqrtReady s u lo hi) (hgt : 1 < hi-lo) :
    SqrtReady (sqrtIteration s u lo hi) u
      (bracketStep u (lo,hi)).1 (bracketStep u (lo,hi)).2 := by
  have hs : ¬ hi-lo ≤ 1 := by omega
  by_cases hm : (midpoint lo hi)^2 < u
  all_goals constructor <;> simp [sqrtIteration,bracketStep,hs,hm,
    h.status,h.argument,h.lower,h.upper,h.zero,h.one,h.two]

@[expose] def sqrtReturn (s : MachineState sqrtProgram) (lo hi : ℕ) :
    MachineState sqrtProgram :=
  {s with pc := 14,naturals := Function.update s.naturals 11 (hi-lo)}

theorem sqrt_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u lo hi : ℕ)
    (h : SqrtReady s u lo hi) (hstop : hi-lo ≤ 1) :
    runFrom sqrtProgram A tape s 2 = sqrtReturn s lo hi := by
  apply sqrt_state_ext
  all_goals simp [runFrom,transition,sqrtProgram,naturalOperation,
    h.pc,h.status,h.lower,h.upper,h.one,not_lt.mpr hstop,sqrtReturn]

end SchurFormal.NativeSqrt
