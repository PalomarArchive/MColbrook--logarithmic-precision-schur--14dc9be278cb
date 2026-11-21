module
public import Schur.ComponentArithmeticProgram
public section
namespace SchurFormal.ComponentArithmeticVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

@[expose] def returned (op : RealOperation) (rightMemory : Bool)
    (s : MachineState (componentProgram op rightMemory)) :
    MachineState (componentProgram op rightMemory) := {s with pc:=18}

@[expose] def rejected (op : RealOperation) (rightMemory : Bool)
    (left right i : ℕ) (s : MachineState (componentProgram op rightMemory)) :
    MachineState (componentProgram op rightMemory) :=
  let u:=loaded op rightMemory left right i s
  {u with pc:=18,naturals:=Function.update u.naturals 11 1}

theorem entryAfter_ready (op : RealOperation) (rightMemory : Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out i : ℕ)
    (h:ComponentReady op rightMemory s b count left right out i) :
    ComponentReady op rightMemory (entryAfter op rightMemory b left right out i s)
      b count left right out (i+1) := by
  constructor <;> norm_num [entryAfter,Function.update_apply,Fin.ext_iff,h.pc,h.status,
    h.precision,h.count,h.left,h.right,h.output,h.index,h.zero,h.one,h.flag,h.realZero]

theorem return_steps (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out i : ℕ)
    (h:ComponentReady op rightMemory s b count left right out i) (hi:count≤ i) :
    runFrom (componentProgram op rightMemory) A tape s 1=returned op rightMemory s := by
  have hn : ¬i<count := by omega
  simp [runFrom,transition,componentProgram,h.pc,h.status,h.count,h.index,hn,returned]

theorem rejected_steps (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out i : ℕ)
    (h:ComponentReady op rightMemory s b count left right out i) (hi:i<count)
    (hop:op=.div)
    (hzero:realValue (rightEntry rightMemory s.memory right i (s.reals 1))=0) :
    runFrom (componentProgram op rightMemory) A tape s 7=
      rejected op rightMemory left right i s := by
  subst op
  rw [show (7:ℕ)=5+2 by decide,runFrom_add,
    load_steps .div rightMemory A tape s b count left right out i h hi]
  apply state_ext
  all_goals simp [runFrom,transition,componentProgram,loaded,rejected,
    h.status,h.precision,h.realZero,hzero]

@[expose] noncomputable def componentLoopState (op : RealOperation) (rightMemory : Bool)
    (b left right out : ℕ) : ℕ→ℕ→MachineState (componentProgram op rightMemory)→
      MachineState (componentProgram op rightMemory)
  | 0,_,s=>returned op rightMemory s
  | fuel+1,i,s=>
    if op=.div ∧ realValue (rightEntry rightMemory s.memory right i (s.reals 1))=0 then
      rejected op rightMemory left right i s
    else componentLoopState op rightMemory b left right out fuel (i+1)
      (entryAfter op rightMemory b left right out i s)

theorem component_loop_return (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (fuel : ℕ) (s : MachineState (componentProgram op rightMemory))
    (b count left right out i : ℕ)
    (h:ComponentReady op rightMemory s b count left right out i) (hfuel:i+fuel=count) :
    ∃steps,steps≤10*fuel+1 ∧
      runFrom (componentProgram op rightMemory) A tape s steps=
        componentLoopState op rightMemory b left right out fuel i s ∧
      (runFrom (componentProgram op rightMemory) A tape s steps).pc=18 ∧
      (runFrom (componentProgram op rightMemory) A tape s steps).status=.running ∧
      (runFrom (componentProgram op rightMemory) A tape s steps).naturals 11≤1 := by
  induction fuel generalizing s i with
  | zero=>
    have hi:count≤ i := by omega
    refine ⟨1,by omega,?_⟩
    rw [return_steps op rightMemory A tape s b count left right out i h hi]
    exact ⟨rfl,rfl,h.status,by simpa [returned,h.flag]⟩
  | succ fuel ih=>
    have hi:i<count := by omega
    by_cases hd:op=.div ∧
        realValue (rightEntry rightMemory s.memory right i (s.reals 1))=0
    · refine ⟨7,by omega,?_⟩
      rw [rejected_steps op rightMemory A tape s b count left right out i h hi hd.1 hd.2]
      exact ⟨by simp [componentLoopState,hd],rfl,h.status,by simp [rejected]⟩
    · have hnz:op=.div→
          realValue (rightEntry rightMemory s.memory right i (s.reals 1))≠0 := by
        intro hop hz
        exact hd ⟨hop,hz⟩
      obtain ⟨steps,hsteps,heq,hpc,hs,hflag⟩:=ih
        (entryAfter op rightMemory b left right out i s) (i+1)
        (entryAfter_ready op rightMemory s b count left right out i h) (by omega)
      refine ⟨10+steps,by omega,?_⟩
      rw [runFrom_add,entry_steps op rightMemory A tape s b count left right out i h hi hnz]
      exact ⟨by simpa [componentLoopState,hd] using heq,hpc,hs,hflag⟩

theorem component_entry_return (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hc:s.naturals 3=count) (hl:s.naturals 4=left)
    (hr:s.naturals 5=right) (ho:s.naturals 6=out) :
    ∃steps,steps≤10*count+6 ∧
      runFrom (componentProgram op rightMemory) A tape s steps=
        componentLoopState op rightMemory b left right out count 0
          (initialized op rightMemory b s) ∧
      (runFrom (componentProgram op rightMemory) A tape s steps).pc=18 ∧
      (runFrom (componentProgram op rightMemory) A tape s steps).status=.running ∧
      (runFrom (componentProgram op rightMemory) A tape s steps).naturals 11≤1 := by
  obtain ⟨steps,hsteps,heq,hret,hstatus,hflag⟩:=component_loop_return op rightMemory A tape
    count (initialized op rightMemory b s) b count left right out 0
    (initialize_ready op rightMemory s b count left right out hs hp hc hl hr ho) (by omega)
  refine ⟨5+steps,by omega,?_⟩
  rw [runFrom_add,initialize_steps op rightMemory A tape s b hpc hs hp]
  exact ⟨heq,hret,hstatus,hflag⟩

#print axioms entryAfter_ready
#print axioms return_steps
#print axioms rejected_steps
#print axioms component_loop_return
#print axioms component_entry_return
end SchurFormal.ComponentArithmeticVM
