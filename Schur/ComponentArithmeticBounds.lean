module
public import Schur.ComponentArithmeticExecution
public import Schur.ScalarExecutionFrame
public section
namespace SchurFormal.ComponentArithmeticVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

@[simp] theorem componentProgram_extraLabels (op : RealOperation) (rightMemory : Bool) :
    (componentProgram op rightMemory).extraLabels=18 := rfl

instance (op:RealOperation) (rightMemory:Bool) : NeZero (componentProgram op rightMemory).literals :=
  ⟨by change (1:ℕ)≠0;decide⟩

@[simp] theorem component_code_0 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 0=.literal 3 0 1 := rfl

@[simp] theorem component_code_1 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 1=.natural 8 0 2 := rfl

@[simp] theorem component_code_2 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 2=.natural 9 1 3 := rfl

@[simp] theorem component_code_3 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 3=.natural 7 0 4 := rfl

@[simp] theorem component_code_4 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 4=.natural 11 0 5 := rfl

@[simp] theorem component_code_5 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 5=.naturalLess 7 3 6 18 := rfl

@[simp] theorem component_code_6 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 6=.naturalArithmetic .add 10 4 7 7 := rfl

@[simp] theorem component_code_7 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 7=.load 0 10 8 := rfl

@[simp] theorem component_code_8 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 8=.naturalArithmetic .add 10 5 7 9 := rfl

@[simp] theorem component_code_9 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 9=(if rightMemory then .load 1 10 10 else .jump 10) := rfl

@[simp] theorem component_code_10 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 10=(if op=.div then .equal 1 3 17 11 else .jump 11) := rfl

@[simp] theorem component_code_11 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 11=.arithmetic op 2 0 1 12 := rfl

@[simp] theorem component_code_12 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 12=.naturalArithmetic .add 10 6 7 13 := rfl

@[simp] theorem component_code_13 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 13=.store 10 2 14 := rfl

@[simp] theorem component_code_14 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 14=.naturalArithmetic .add 7 7 9 5 := rfl

@[simp] theorem component_code_15 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 15=.halt 0 := rfl

@[simp] theorem component_code_16 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 16=.halt 0 := rfl

@[simp] theorem component_code_17 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 17=.natural 11 1 18 := rfl

@[simp] theorem component_code_18 (op:RealOperation) (rightMemory:Bool) :
    (componentProgram op rightMemory).code 18=.halt 0 := rfl

structure ComponentBounded (op : RealOperation) (rightMemory : Bool)
    (s : MachineState (componentProgram op rightMemory)) (b M : ℕ) : Prop where
  naturals:∀r,s.naturals r≤M
  index:s.naturals 7≤s.naturals 3
  leftCapacity:s.naturals 4+s.naturals 3+1≤M
  rightCapacity:s.naturals 5+s.naturals 3+1≤M
  outputCapacity:s.naturals 6+s.naturals 3+1≤M
  zero:s.naturals 8=0
  one:s.naturals 9=1
  precision:s.precision=some b
  pc:5≤s.pc.val
  phase:6≤s.pc.val→s.pc.val≤14→s.naturals 7<s.naturals 3

theorem component_bounded_initialize (op : RealOperation) (rightMemory : Bool)
    (s:MachineState (componentProgram op rightMemory)) (b count left right out M:ℕ)
    (hc:s.naturals 3=count) (hl:s.naturals 4=left)
    (hr:s.naturals 5=right) (ho:s.naturals 6=out)
    (hp:s.precision=some b) (hM:∀r,s.naturals r≤M)
    (hleft:left+count+1≤M) (hright:right+count+1≤M) (hout:out+count+1≤M) :
    ComponentBounded op rightMemory (initialized op rightMemory b s) b M := by
  constructor
  · intro r
    simp only [initialized,Function.update_apply]
    split_ifs <;> first | exact hM _ | omega
  all_goals norm_num [initialized,Function.update_apply,Fin.ext_iff,hc,hl,hr,ho,hp]
  all_goals omega

theorem component_bounded_transition (op : RealOperation) (rightMemory : Bool)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram op rightMemory)) (b M:ℕ)
    (h:ComponentBounded op rightMemory s b M) :
    ComponentBounded op rightMemory (transition (componentProgram op rightMemory) A tape s) b M := by
  by_cases hs:s.status=.running
  · have hM:=h.naturals
    have hi:=h.index
    have hl:=h.leftCapacity
    have hr:=h.rightCapacity
    have ho:=h.outputCapacity
    have hz:=h.zero
    have h1:=h.one
    have hp:=h.precision
    have hpc:=h.pc
    have hphase:=h.phase
    generalize heq:s.pc=pc
    change Fin 19 at pc
    have hpc':5≤pc.val := by simpa [heq] using hpc
    have hphase':6≤pc.val→pc.val≤14→s.naturals 7<s.naturals 3 := by
      simpa [heq] using hphase
    fin_cases pc <;> norm_num at hpc'
    all_goals try have hlt:s.naturals 7<s.naturals 3:=hphase' (by decide) (by decide)
    all_goals simp [transition,hs,heq,hp,naturalOperation,hz,h1]
    all_goals (try split_ifs) <;> constructor
    all_goals
      first
      | (intro r;simp [Function.update_apply,Fin.ext_iff] <;> (try split_ifs) <;>
          first | exact hM _ | omega)
      | (simp [Function.update_apply,Fin.ext_iff] <;> (try split_ifs) <;> omega)
  · cases hstatus:s.status <;> simp_all [transition]

theorem component_bounded_runFrom (op : RealOperation) (rightMemory : Bool)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram op rightMemory)) (b M k:ℕ)
    (h:ComponentBounded op rightMemory s b M) :
    ComponentBounded op rightMemory (runFrom (componentProgram op rightMemory) A tape s k) b M := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact component_bounded_transition op rightMemory A tape _ b M ih

theorem component_entry_all_naturals_bound (op : RealOperation) (rightMemory : Bool)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram op rightMemory)) (b count left right out M:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hc:s.naturals 3=count) (hl:s.naturals 4=left)
    (hr:s.naturals 5=right) (ho:s.naturals 6=out)
    (hM:∀r,s.naturals r≤M)
    (hleft:left+count+1≤M) (hright:right+count+1≤M) (hout:out+count+1≤M) :
    ∀k,∀r,(runFrom (componentProgram op rightMemory) A tape s k).naturals r≤M := by
  intro k
  by_cases hk:k<5
  · interval_cases k <;> intro r
    all_goals simp [runFrom,transition,componentProgram,hpc,hs,hp,Function.update_apply]
    all_goals first | exact hM _ | (split_ifs <;> first | exact hM _ | omega)
  · have h5:5≤k:=by omega
    have hrun:runFrom (componentProgram op rightMemory) A tape s k=
        runFrom (componentProgram op rightMemory) A tape (initialized op rightMemory b s) (k-5) := by
      nth_rw 1 [show k=5+(k-5) by omega]
      rw [runFrom_add,initialize_steps op rightMemory A tape s b hpc hs hp]
    rw [hrun]
    exact (component_bounded_runFrom op rightMemory A tape _ b M (k-5)
      (component_bounded_initialize op rightMemory s b count left right out M
        hc hl hr ho hp hM hleft hright hout)).naturals

theorem component_natural_frame (op : RealOperation) (rightMemory : Bool)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram op rightMemory)) (k:ℕ)
    (r:Fin ((componentProgram op rightMemory).extraNaturals+3)) (hr:r.val<7) :
    (runFrom (componentProgram op rightMemory) A tape s k).naturals r=s.naturals r := by
  apply runFrom_natural_frame
  intro j hj
  generalize (runFrom (componentProgram op rightMemory) A tape s j).pc=pc
  change Fin 19 at pc
  fin_cases pc <;> simp [writesNatural,Fin.ext_iff] <;>
    (try split_ifs) <;> simp_all <;> omega

#print axioms component_bounded_initialize
#print axioms component_bounded_transition
#print axioms component_bounded_runFrom
#print axioms component_entry_all_naturals_bound
#print axioms component_natural_frame
end SchurFormal.ComponentArithmeticVM
