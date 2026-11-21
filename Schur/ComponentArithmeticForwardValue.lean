module
public import Schur.ComponentArithmeticExecution
public section
namespace SchurFormal.ComponentArithmeticVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

structure ComponentForwardMemory (op : RealOperation) (rightMemory : Bool)
    (s:MachineState (componentProgram op rightMemory)) (b count left right out completed:ℕ)
    (memory:ℕ → BinaryFloat) (coefficient:BinaryFloat) : Prop where
  constant:rightMemory=false → s.reals 1=coefficient
  inputLeft:∀j,completed ≤ j → j < count → s.memory (left+j)=memory (left+j)
  inputRight:rightMemory=true → ∀j,completed ≤ j → j < count → s.memory (right+j)=memory (right+j)
  filled:∀j,j < completed → s.memory (out+j)=entryFloat op rightMemory b left right j memory coefficient
  outside:∀address,address < out∨out+count ≤ address → s.memory address=memory address

theorem entryFloat_eq_original_forward (op:RealOperation) (rightMemory:Bool)
    (s:MachineState (componentProgram op rightMemory)) (b count left right out i completed:ℕ)
    (memory:ℕ → BinaryFloat) (coefficient:BinaryFloat)
    (h:ComponentForwardMemory op rightMemory s b count left right out completed memory coefficient)
    (hi:i < count) (hfuture:completed ≤ i) :
    entryFloat op rightMemory b left right i s.memory (s.reals 1)=
      entryFloat op rightMemory b left right i memory coefficient := by
  by_cases hbool:rightMemory=true
  · simp [entryFloat,rightEntry,hbool,h.inputLeft i hfuture hi,h.inputRight hbool i hfuture hi]
  · have hfalse:rightMemory=false := by cases rightMemory  <;> simp_all
    simp [entryFloat,rightEntry,hfalse,h.inputLeft i hfuture hi,h.constant hfalse]

theorem rightEntry_eq_original_forward (op:RealOperation) (rightMemory:Bool)
    (s:MachineState (componentProgram op rightMemory)) (b count left right out i completed:ℕ)
    (memory:ℕ → BinaryFloat) (coefficient:BinaryFloat)
    (h:ComponentForwardMemory op rightMemory s b count left right out completed memory coefficient)
    (hi:i < count) (hfuture:completed ≤ i) :
    rightEntry rightMemory s.memory right i (s.reals 1)=
      rightEntry rightMemory memory right i coefficient := by
  by_cases hbool:rightMemory=true
  · simp [rightEntry,hbool,h.inputRight hbool i hfuture hi]
  · have hfalse:rightMemory=false := by cases rightMemory  <;> simp_all
    simp [rightEntry,hfalse,h.constant hfalse]

theorem component_memory_step_forward (op:RealOperation) (rightMemory:Bool)
    (s:MachineState (componentProgram op rightMemory)) (b count left right out i:ℕ)
    (memory:ℕ → BinaryFloat) (coefficient:BinaryFloat)
    (h:ComponentForwardMemory op rightMemory s b count left right out i memory coefficient)
    (hi:i < count) (hleft:out ≤ left ∨ left+count ≤ out) (hright:rightMemory=true → out ≤ right ∨ right+count ≤ out) :
    ComponentForwardMemory op rightMemory (entryAfter op rightMemory b left right out i s)
      b count left right out (i+1) memory coefficient := by
  constructor
  · intro hfalse
    simp [entryAfter,rightEntry,hfalse,Function.update_apply,Fin.ext_iff,h.constant hfalse]
  · intro j hfuture hj
    have hneq:left+j≠out+i := by rcases hleft with hleft | hleft <;> omega
    simpa [entryAfter,Function.update_apply,hneq] using h.inputLeft j (by omega) hj
  · intro htrue j hfuture hj
    have hr:=hright htrue
    have hneq:right+j≠out+i := by rcases hr with hr | hr <;> omega
    simpa [entryAfter,Function.update_apply,hneq] using h.inputRight htrue j (by omega) hj
  · intro j hj
    by_cases heq:j=i
    · subst j
      simpa [entryAfter] using
        entryFloat_eq_original_forward op rightMemory s b count left right out i i memory coefficient h hi le_rfl
    · have hji:j < i := by omega
      have hneq:out+j≠out+i := by omega
      simpa [entryAfter,Function.update_apply,heq] using h.filled j hji
  · intro address ha
    have hneq:address≠out+i := by omega
    simpa [entryAfter,Function.update_apply,hneq] using h.outside address ha

theorem component_memory_initial_forward (op:RealOperation) (rightMemory:Bool)
    (s:MachineState (componentProgram op rightMemory)) (b count left right out:ℕ) :
    ComponentForwardMemory op rightMemory (initialized op rightMemory b s)
      b count left right out 0 s.memory (s.reals 1) := by
  constructor
  · intro hfalse
    norm_num [initialized,Function.update_apply,Fin.ext_iff]
  · intro j hfuture hj; rfl
  · intro htrue j hfuture hj; rfl
  · intro j hj;omega
  · intro address ha;rfl

theorem component_loop_memory_forward (op:RealOperation) (rightMemory:Bool)
    (fuel:ℕ) (s:MachineState (componentProgram op rightMemory))
    (b count left right out i:ℕ) (memory:ℕ → BinaryFloat) (coefficient:BinaryFloat)
    (hready:ComponentReady op rightMemory s b count left right out i)
    (h:ComponentForwardMemory op rightMemory s b count left right out i memory coefficient)
    (hfuel:i+fuel=count) (hleft:out ≤ left ∨ left+count ≤ out)
    (hright:rightMemory=true → out ≤ right ∨ right+count ≤ out)
    (hdiv:∀j,j < count → op=.div → realValue (rightEntry rightMemory memory right j coefficient)≠0) :
    (componentLoopState op rightMemory b left right out fuel i s).naturals 11=0 ∧
      ComponentForwardMemory op rightMemory (componentLoopState op rightMemory b left right out fuel i s)
        b count left right out count memory coefficient := by
  induction fuel generalizing s i with
  | zero=>
    have heq:i=count := by omega
    subst i
    exact ⟨hready.flag,⟨h.constant,h.inputLeft,h.inputRight,h.filled,h.outside⟩⟩
  | succ fuel ih=>
    have hi:i < count := by omega
    have hr:=rightEntry_eq_original_forward op rightMemory s b count left right out i i memory coefficient h hi le_rfl
    have hnz:¬(op=.div ∧ realValue (rightEntry rightMemory s.memory right i (s.reals 1))=0) := by
      intro hd
      exact hdiv i hi hd.1 (by simpa only [hr] using hd.2)
    rw [componentLoopState,if_neg hnz]
    exact ih (entryAfter op rightMemory b left right out i s) (i+1)
      (entryAfter_ready op rightMemory s b count left right out i hready)
      (component_memory_step_forward op rightMemory s b count left right out i memory coefficient h hi hleft hright)
      (by omega)

theorem component_entry_value_forward (op:RealOperation) (rightMemory:Bool) {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap → Bool)
    (s:MachineState (componentProgram op rightMemory)) (b count left right out:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hc:s.naturals 3=count) (hl:s.naturals 4=left)
    (hr:s.naturals 5=right) (ho:s.naturals 6=out)
    (hleft:out ≤ left ∨ left+count ≤ out) (hright:rightMemory=true → out ≤ right ∨ right+count ≤ out)
    (hdiv:∀j,j < count → op=.div → realValue (rightEntry rightMemory s.memory right j (s.reals 1))≠0) :
    ∃steps,steps ≤ 10*count+6 ∧
      (runFrom (componentProgram op rightMemory) A tape s steps).pc=18 ∧
      (runFrom (componentProgram op rightMemory) A tape s steps).status=.running ∧
      (runFrom (componentProgram op rightMemory) A tape s steps).naturals 11=0 ∧
      (∀j,j < count → (runFrom (componentProgram op rightMemory) A tape s steps).memory (out+j)=
        entryFloat op rightMemory b left right j s.memory (s.reals 1)) ∧
      (∀address,address < out∨out+count ≤ address → 
        (runFrom (componentProgram op rightMemory) A tape s steps).memory address=s.memory address) := by
  obtain ⟨steps,hsteps,heq,hret,hstatus,hflag⟩:=component_entry_return op rightMemory A tape s
    b count left right out hpc hs hp hc hl hr ho
  have hvalue:=component_loop_memory_forward op rightMemory count (initialized op rightMemory b s)
    b count left right out 0 s.memory (s.reals 1)
    (initialize_ready op rightMemory s b count left right out hs hp hc hl hr ho)
    (component_memory_initial_forward op rightMemory s b count left right out) (by omega) hleft hright hdiv
  refine ⟨steps,hsteps,hret,hstatus,?_⟩
  rw [heq]
  exact ⟨hvalue.1,hvalue.2.filled,hvalue.2.outside⟩

#print axioms entryFloat_eq_original_forward
#print axioms rightEntry_eq_original_forward
#print axioms component_memory_step_forward
#print axioms component_memory_initial_forward
#print axioms component_loop_memory_forward
#print axioms component_entry_value_forward
end SchurFormal.ComponentArithmeticVM
