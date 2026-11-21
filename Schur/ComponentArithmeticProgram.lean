module
public import Schur.ComplexRounding
public import Schur.ExecutionComposition
public import Mathlib.Tactic
public section
namespace SchurFormal.ComponentArithmeticVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

@[expose] def componentProgram (op : RealOperation) (rightMemory : Bool) : Program where
  realRegisters:=4
  extraNaturals:=9
  extraLabels:=18
  literals:=1
  constants:=fun _=>0
  code pc:=match pc.val with
    | 0=>.literal 3 0 1
    | 1=>.natural 8 0 2
    | 2=>.natural 9 1 3
    | 3=>.natural 7 0 4
    | 4=>.natural 11 0 5
    | 5=>.naturalLess 7 3 6 18
    | 6=>.naturalArithmetic .add 10 4 7 7
    | 7=>.load 0 10 8
    | 8=>.naturalArithmetic .add 10 5 7 9
    | 9=>if rightMemory then .load 1 10 10 else .jump 10
    | 10=>if op=.div then .equal 1 3 17 11 else .jump 11
    | 11=>.arithmetic op 2 0 1 12
    | 12=>.naturalArithmetic .add 10 6 7 13
    | 13=>.store 10 2 14
    | 14=>.naturalArithmetic .add 7 7 9 5
    | 17=>.natural 11 1 18
    | _=>.halt 0

instance (op : RealOperation) (rightMemory : Bool) :
    NeZero (componentProgram op rightMemory).realRegisters := ⟨by change (4 : ℕ) ≠ 0; decide⟩

@[simp] theorem componentProgram_extraNaturals (op : RealOperation) (rightMemory : Bool) :
    (componentProgram op rightMemory).extraNaturals=9 := rfl

@[simp] theorem componentProgram_realRegisters (op : RealOperation) (rightMemory : Bool) :
    (componentProgram op rightMemory).realRegisters=4 := rfl

theorem state_ext (op : RealOperation) (rightMemory : Bool)
    {s t : MachineState (componentProgram op rightMemory)}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals)
    (hm:s.memory=t.memory) (hp:s.precision=t.precision)
    (hb:s.usedBits=t.usedBits) (hs:s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

@[expose] def rightEntry (rightMemory : Bool) (memory : ℕ→BinaryFloat)
    (base i : ℕ) (coefficient : BinaryFloat) : BinaryFloat :=
  if rightMemory then memory (base+i) else coefficient

structure ComponentReady (op : RealOperation) (rightMemory : Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out index : ℕ) : Prop where
  pc:s.pc=5
  status:s.status=.running
  precision:s.precision=some b
  count:s.naturals 3=count
  left:s.naturals 4=left
  right:s.naturals 5=right
  output:s.naturals 6=out
  index:s.naturals 7=index
  zero:s.naturals 8=0
  one:s.naturals 9=1
  flag:s.naturals 11=0
  realZero:realValue (s.reals 3)=0

@[expose] noncomputable def initialized (op : RealOperation) (rightMemory : Bool)
    (b : ℕ) (s : MachineState (componentProgram op rightMemory)) :
    MachineState (componentProgram op rightMemory) :=
  {s with
    pc:=5
    reals:=Function.update s.reals 3 (roundBits b 0)
    naturals:=Function.update (Function.update (Function.update
      (Function.update s.naturals 8 0) 9 1) 7 0) 11 0}

@[expose] noncomputable def entryFloat (op : RealOperation) (rightMemory : Bool)
    (b left right i : ℕ) (memory : ℕ→BinaryFloat) (coefficient : BinaryFloat) : BinaryFloat :=
  roundBits b (realOperation op (realValue (memory (left+i)))
    (realValue (rightEntry rightMemory memory right i coefficient)))

@[expose] noncomputable def entryAfter (op : RealOperation) (rightMemory : Bool)
    (b left right out i : ℕ) (s : MachineState (componentProgram op rightMemory)) :
    MachineState (componentProgram op rightMemory) :=
  let y:=rightEntry rightMemory s.memory right i (s.reals 1)
  let z:=entryFloat op rightMemory b left right i s.memory (s.reals 1)
  {s with
    pc:=5
    reals:=Function.update (Function.update (Function.update s.reals 0 (s.memory (left+i))) 1 y) 2 z
    naturals:=Function.update (Function.update s.naturals 10 (out+i)) 7 (i+1)
    memory:=Function.update s.memory (out+i) z}

theorem initialize_steps (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (b : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b) :
    runFrom (componentProgram op rightMemory) A tape s 5=initialized op rightMemory b s := by
  apply state_ext
  all_goals simp [runFrom,transition,componentProgram,hpc,hs,hp,initialized]

theorem initialize_ready (op : RealOperation) (rightMemory : Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out : ℕ)
    (hs:s.status=.running) (hp:s.precision=some b)
    (hc:s.naturals 3=count) (hl:s.naturals 4=left)
    (hr:s.naturals 5=right) (ho:s.naturals 6=out) :
    ComponentReady op rightMemory (initialized op rightMemory b s) b count left right out 0 := by
  constructor <;> norm_num [initialized,Function.update_apply,Fin.ext_iff,hs,hp,hc,hl,hr,ho,roundBits,realValue,floatZero]

@[expose] def loaded (op : RealOperation) (rightMemory : Bool)
    (left right i : ℕ) (s : MachineState (componentProgram op rightMemory)) :
    MachineState (componentProgram op rightMemory) :=
  {s with
    pc:=10
    reals:=Function.update (Function.update s.reals 0 (s.memory (left+i))) 1
      (rightEntry rightMemory s.memory right i (s.reals 1))
    naturals:=Function.update s.naturals 10 (right+i)}

@[expose] noncomputable def computed (op : RealOperation) (rightMemory : Bool)
    (b : ℕ) (s : MachineState (componentProgram op rightMemory)) :
    MachineState (componentProgram op rightMemory) :=
  {s with
    pc:=12
    reals:=Function.update s.reals 2
      (roundBits b (realOperation op (realValue (s.reals 0)) (realValue (s.reals 1))))}

@[expose] def stored (op : RealOperation) (rightMemory : Bool)
    (out i : ℕ) (s : MachineState (componentProgram op rightMemory)) :
    MachineState (componentProgram op rightMemory) :=
  {s with
    pc:=5
    naturals:=Function.update (Function.update s.naturals 10 (out+i)) 7 (i+1)
    memory:=Function.update s.memory (out+i) (s.reals 2)}

theorem load_steps (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out i : ℕ)
    (h:ComponentReady op rightMemory s b count left right out i) (hi:i<count) :
    runFrom (componentProgram op rightMemory) A tape s 5=loaded op rightMemory left right i s := by
  cases rightMemory <;> apply state_ext
  all_goals simp [runFrom,transition,componentProgram,h.pc,h.status,h.count,h.left,
    h.right,h.index,hi,loaded,rightEntry,naturalOperation]

theorem compute_steps (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (b : ℕ)
    (hpc:s.pc=10) (hs:s.status=.running) (hp:s.precision=some b)
    (hz:realValue (s.reals 3)=0) (hdiv:op=.div → realValue (s.reals 1)≠0) :
    runFrom (componentProgram op rightMemory) A tape s 2=computed op rightMemory b s := by
  by_cases hd:op=.div
  · subst op
    have hnz:=hdiv rfl
    apply state_ext
    all_goals simp [runFrom,transition,componentProgram,hpc,hs,hp,hz,hnz,computed]
  · apply state_ext
    all_goals simp [runFrom,transition,componentProgram,hpc,hs,hp,hd,computed]

theorem store_steps (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (out i : ℕ)
    (hpc:s.pc=12) (hs:s.status=.running)
    (ho:s.naturals 6=out) (hi:s.naturals 7=i) (h1:s.naturals 9=1) :
    runFrom (componentProgram op rightMemory) A tape s 3=stored op rightMemory out i s := by
  apply state_ext
  all_goals simp [runFrom,transition,componentProgram,hpc,hs,ho,hi,h1,stored,naturalOperation]

theorem entry_steps (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out i : ℕ)
    (h:ComponentReady op rightMemory s b count left right out i) (hi:i<count)
    (hdiv:op=.div → realValue (rightEntry rightMemory s.memory right i (s.reals 1))≠0) :
    runFrom (componentProgram op rightMemory) A tape s 10=
      entryAfter op rightMemory b left right out i s := by
  have hload:=load_steps op rightMemory A tape s b count left right out i h hi
  let u:=loaded op rightMemory left right i s
  have hcompute:=compute_steps op rightMemory A tape u b rfl h.status h.precision
    (by simpa [u,loaded] using h.realZero)
    (by simpa [u,loaded] using hdiv)
  let v:=computed op rightMemory b u
  have hstore:=store_steps op rightMemory A tape v out i rfl h.status
    (by simpa [v,computed,u,loaded,Function.update_apply,Fin.ext_iff] using h.output)
    (by simpa [v,computed,u,loaded,Function.update_apply,Fin.ext_iff] using h.index)
    (by simpa [v,computed,u,loaded,Function.update_apply,Fin.ext_iff] using h.one)
  rw [show (10:ℕ)=5+(2+3) by decide,runFrom_add,hload,runFrom_add,hcompute,hstore]
  apply state_ext
  all_goals norm_num [stored,v,computed,u,loaded,entryAfter,entryFloat,Function.update_apply,Fin.ext_iff]

#print axioms load_steps
#print axioms compute_steps
#print axioms store_steps

#print axioms initialize_steps
#print axioms initialize_ready
#print axioms entry_steps
end SchurFormal.ComponentArithmeticVM
