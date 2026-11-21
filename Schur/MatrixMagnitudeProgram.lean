module
public import Schur.MagnitudeGuard
public import Schur.ExecutionComposition
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.MagnitudeScanVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

@[expose] def scanProgram : Program where
  realRegisters:=3
  extraNaturals:=7
  extraLabels:=12
  literals:=0
  constants:=Fin.elim0
  code pc:=match pc.val with
    | 0=>.natural 5 0 1
    | 1=>.natural 6 0 2
    | 2=>.natural 7 1 3
    | 3=>.natural 9 0 4
    | 4=>.naturalLess 5 3 5 12
    | 5=>.naturalArithmetic .add 8 4 5 6
    | 6=>.load 2 8 7
    | 7=>.less 0 2 8 11
    | 8=>.less 2 1 9 11
    | 9=>.naturalArithmetic .add 5 5 7 4
    | 11=>.natural 9 1 12
    | _=>.halt 0

instance : NeZero scanProgram.realRegisters := ⟨by decide⟩

theorem state_ext {s t : MachineState scanProgram}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals)
    (hm:s.memory=t.memory) (hp:s.precision=t.precision)
    (hb:s.usedBits=t.usedBits) (hs:s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

structure ScanReady (s : MachineState scanProgram) (count base index : ℕ) : Prop where
  pc:s.pc=4
  status:s.status=.running
  count:s.naturals 3=count
  base:s.naturals 4=base
  index:s.naturals 5=index
  zero:s.naturals 6=0
  one:s.naturals 7=1
  flag:s.naturals 9=0

@[expose] def initialized (s : MachineState scanProgram) : MachineState scanProgram :=
  {s with
    pc:=4

    naturals:=Function.update (Function.update
      (Function.update (Function.update s.naturals 5 0) 6 0) 7 1) 9 0}

@[expose] def accepted (s : MachineState scanProgram) (base index : ℕ) : MachineState scanProgram :=
  {s with
    pc:=4
    reals:=Function.update s.reals 2 (s.memory (base+index))
    naturals:=Function.update (Function.update s.naturals 8 (base+index)) 5 (index+1)}

@[expose] def rejected (s : MachineState scanProgram) (base index : ℕ) : MachineState scanProgram :=
  {s with
    pc:=12
    reals:=Function.update s.reals 2 (s.memory (base+index))
    naturals:=Function.update (Function.update s.naturals 8 (base+index)) 9 1}

@[expose] def returned (s : MachineState scanProgram) : MachineState scanProgram :=
  {s with pc:=12}

theorem initialize_steps {n cap : ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (hpc:s.pc=0) (hs:s.status=.running) :
    runFrom scanProgram A tape s 4=initialized s := by
  apply state_ext
  all_goals simp [runFrom,transition,scanProgram,hpc,hs,initialized]

theorem initialize_ready (s:MachineState scanProgram) (count base:ℕ)
    (hs:s.status=.running) (hc:s.naturals 3=count) (hb:s.naturals 4=base) :
    ScanReady (initialized s) count base 0 := by
  constructor <;> simp [initialized,hs,hc,hb]

theorem accepted_ready (s:MachineState scanProgram) (count base i:ℕ)
    (h:ScanReady s count base i) :
    ScanReady (accepted s base i) count base (i+1) := by
  constructor <;> simp [accepted,h.status,h.count,h.base,h.zero,h.one,h.flag]

theorem accepted_steps {n cap : ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (count base i:ℕ) (h:ScanReady s count base i)
    (hi:i<count)
    (hlo:realValue (s.reals 0)<realValue (s.memory (base+i)))
    (hup:realValue (s.memory (base+i))<realValue (s.reals 1)) :
    runFrom scanProgram A tape s 6=accepted s base i := by
  apply state_ext
  all_goals simp [runFrom,transition,scanProgram,h.pc,h.status,h.count,h.base,h.index,
    h.zero,h.one,hi,hlo,hup,accepted,naturalOperation]

theorem rejected_lower_steps {n cap : ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (count base i:ℕ) (h:ScanReady s count base i)
    (hi:i<count) (hlo:¬realValue (s.reals 0)<realValue (s.memory (base+i))) :
    runFrom scanProgram A tape s 5=rejected s base i := by
  apply state_ext
  all_goals simp [runFrom,transition,scanProgram,h.pc,h.status,h.count,h.base,h.index,
    h.zero,h.one,hi,hlo,rejected,naturalOperation]

theorem rejected_upper_steps {n cap : ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (count base i:ℕ) (h:ScanReady s count base i)
    (hi:i<count) (hlo:realValue (s.reals 0)<realValue (s.memory (base+i)))
    (hup:¬realValue (s.memory (base+i))<realValue (s.reals 1)) :
    runFrom scanProgram A tape s 6=rejected s base i := by
  apply state_ext
  all_goals simp [runFrom,transition,scanProgram,h.pc,h.status,h.count,h.base,h.index,
    h.zero,h.one,hi,hlo,hup,rejected,naturalOperation]

theorem return_steps {n cap : ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (count base i:ℕ) (h:ScanReady s count base i)
    (hi:count ≤ i) : runFrom scanProgram A tape s 1=returned s := by
  apply state_ext
  all_goals simp [runFrom,transition,scanProgram,h.pc,h.status,h.count,h.index,
    not_lt_of_ge hi,returned]

#print axioms initialize_steps
#print axioms initialize_ready
#print axioms accepted_ready
#print axioms accepted_steps
#print axioms rejected_lower_steps
#print axioms rejected_upper_steps
#print axioms return_steps
end SchurFormal.MagnitudeScanVM
