module
public import Schur.RoundedTrace
public import Schur.MatrixMultiplyProgram
public import Schur.ExecutionComposition
public section
namespace SchurFormal.TraceSumVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

@[expose] def traceProgram : Program where
  realRegisters:=2
  extraNaturals:=7
  extraLabels:=14
  literals:=1
  constants:=fun _=>0
  code pc:=match pc.val with
    | 0=>.natural 6 0 1
    | 1=>.natural 7 1 2
    | 2=>.natural 8 2 3
    | 3=>.natural 5 0 4
    | 4=>.literal 0 0 5
    | 5=>.naturalLess 5 3 6 14
    | 6=>.naturalArithmetic .mul 9 3 5 7
    | 7=>.naturalArithmetic .add 9 9 5 8
    | 8=>.naturalArithmetic .mul 9 9 8 9
    | 9=>.naturalArithmetic .add 9 9 4 10
    | 10=>.load 1 9 11
    | 11=>.arithmetic .add 0 0 1 12
    | 12=>.naturalArithmetic .add 5 5 7 5
    | _=>.halt 0

instance : NeZero traceProgram.realRegisters := ⟨by decide⟩

@[expose] noncomputable def roundedPrefix (b:ℕ) (f:ℕ→ℝ) : ℕ→ℝ
  | 0=>0
  | k+1=>realValue (roundBits b (roundedPrefix b f k+f k))

theorem roundedPrefix_eq_ofFn (b:ℕ) (f:ℕ→ℝ) (k:ℕ) :
    roundedPrefix b f k=
      RoundedSum.roundedRealSum b (List.ofFn (fun i:Fin k=>f i.val)).reverse := by
  induction k with
  | zero=>simp [roundedPrefix,RoundedSum.roundedRealSum]
  | succ k ih=>
    rw [roundedPrefix,ih,List.ofFn_succ_last,List.reverse_append]
    rfl

theorem roundedPrefix_matrix (b m base:ℕ) (memory:ℕ→BinaryFloat)
    (C:Matrix (Fin m) (Fin m) ℂ)
    (hmem:∀i j,memoryComplex memory base m i.val j.val=C i j) :
    roundedPrefix b (fun i=>realValue (memory (address base m i i))) m=
      RoundedSum.roundedTrace b C := by
  rw [roundedPrefix_eq_ofFn]
  unfold RoundedSum.roundedTrace
  have hf:(fun i:Fin m=>realValue (memory (address base m i.val i.val)))=
      (fun i:Fin m=>(C i i).re) := by
    funext i
    exact congrArg Complex.re (hmem i i)
  rw [hf]

theorem trace_state_ext {s t:MachineState traceProgram}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals)
    (hm:s.memory=t.memory) (hp:s.precision=t.precision)
    (hb:s.usedBits=t.usedBits) (hs:s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

structure TraceReady (s:MachineState traceProgram) (b m base i:ℕ) : Prop where
  pc:s.pc=5
  status:s.status=.running
  precision:s.precision=some b
  order:s.naturals 3=m
  source:s.naturals 4=base
  index:s.naturals 5=i
  zero:s.naturals 6=0
  one:s.naturals 7=1
  two:s.naturals 8=2

@[expose] noncomputable def initialized (b:ℕ) (s:MachineState traceProgram) :
    MachineState traceProgram :=
  {s with
    pc:=5
    reals:=Function.update s.reals 0 (roundBits b 0)
    naturals:=Function.update (Function.update (Function.update (Function.update
      s.naturals 6 0) 7 1) 8 2) 5 0}

@[expose] noncomputable def entryAfter (b m base i:ℕ) (s:MachineState traceProgram) :
    MachineState traceProgram :=
  let x:=s.memory (address base m i i)
  {s with
    pc:=5
    reals:=Function.update (Function.update s.reals 1 x) 0
      (roundBits b (realValue (s.reals 0)+realValue x))
    naturals:=Function.update (Function.update s.naturals 9 (address base m i i)) 5 (i+1)}

theorem initialize_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState traceProgram)
    (b:ℕ) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b) :
    runFrom traceProgram A tape s 5=initialized b s := by
  apply trace_state_ext
  all_goals simp [runFrom,transition,traceProgram,hpc,hs,hp,initialized]

theorem initialize_ready (s:MachineState traceProgram) (b m base:ℕ)
    (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hbase:s.naturals 4=base) :
    TraceReady (initialized b s) b m base 0 := by
  constructor <;> simp [initialized,hs,hp,hm,hbase]

theorem entry_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState traceProgram)
    (b m base i:ℕ) (h:TraceReady s b m base i) (hi:i<m) :
    runFrom traceProgram A tape s 8=entryAfter b m base i s := by
  apply trace_state_ext
  all_goals simp [runFrom,transition,traceProgram,h.pc,h.status,h.precision,h.order,
    h.source,h.index,h.zero,h.one,h.two,hi,entryAfter,address,naturalOperation,realOperation]

theorem entryAfter_ready (s:MachineState traceProgram) (b m base i:ℕ)
    (h:TraceReady s b m base i) : TraceReady (entryAfter b m base i s) b m base (i+1) := by
  constructor <;> simp [entryAfter,h.status,h.precision,h.order,h.source,h.zero,h.one,h.two]

theorem return_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState traceProgram)
    (b m base i:ℕ) (h:TraceReady s b m base i) (hi:m ≤ i) :
    runFrom traceProgram A tape s 1={s with pc:=14} := by
  have hn:¬i<m := by omega
  simp [runFrom,transition,traceProgram,h.pc,h.status,h.order,h.index,hn]

#print axioms roundedPrefix_eq_ofFn
#print axioms roundedPrefix_matrix
#print axioms trace_state_ext
#print axioms initialize_steps
#print axioms initialize_ready
#print axioms entry_steps
#print axioms entryAfter_ready
#print axioms return_steps
end SchurFormal.TraceSumVM
