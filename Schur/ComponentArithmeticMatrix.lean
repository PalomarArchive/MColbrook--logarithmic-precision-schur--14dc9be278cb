module
public import Schur.ComponentArithmeticValue
public import Schur.ComponentArithmeticBounds
public import Schur.MatrixMultiplyProgram
public import Schur.MatrixRounding
public section
namespace SchurFormal.ComponentArithmeticVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem component_transition_metadata (op:RealOperation) (rightMemory:Bool)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram op rightMemory)) :
    (transition (componentProgram op rightMemory) A tape s).precision=s.precision ∧
      (transition (componentProgram op rightMemory) A tape s).usedBits=s.usedBits := by
  by_cases hs:s.status=.running
  · generalize heq:s.pc=pc
    change Fin 19 at pc
    fin_cases pc
    all_goals cases hp:s.precision <;> simp [transition,hs,heq,hp]
    all_goals (try split_ifs) <;> simp_all
  · cases hstatus:s.status <;> simp_all [transition]

theorem component_metadata (op:RealOperation) (rightMemory:Bool)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram op rightMemory)) (k:ℕ) :
    (runFrom (componentProgram op rightMemory) A tape s k).precision=s.precision ∧
      (runFrom (componentProgram op rightMemory) A tape s k).usedBits=s.usedBits := by
  induction k with
  | zero=>exact ⟨rfl,rfl⟩
  | succ k ih=>
    have h:=component_transition_metadata op rightMemory A tape
      (runFrom (componentProgram op rightMemory) A tape s k)
    exact ⟨h.1.trans ih.1,h.2.trans ih.2⟩

theorem component_constant_frame (op:RealOperation) {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram op false)) (k:ℕ) :
    (runFrom (componentProgram op false) A tape s k).reals 1=s.reals 1 := by
  apply runFrom_real_frame
  intro j hj
  generalize (runFrom (componentProgram op false) A tape s j).pc=pc
  change Fin 19 at pc
  fin_cases pc <;> simp [writesReal,Fin.ext_iff] <;> (try split_ifs) <;> simp_all

theorem component_add_matrix_return {n cap m:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram .add true)) (b left right out:ℕ)
    (X Y:Matrix (Fin m) (Fin m) ℂ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hc:s.naturals 3=2*m*m) (hl:s.naturals 4=left)
    (hr:s.naturals 5=right) (ho:s.naturals 6=out)
    (hleft:left+2*m*m ≤ out) (hright:right+2*m*m ≤ out)
    (hx:∀i j,memoryComplex s.memory left m i.val j.val=X i j)
    (hy:∀i j,memoryComplex s.memory right m i.val j.val=Y i j) :
    ∃steps,steps ≤ 20*m*m+6 ∧
      (runFrom (componentProgram .add true) A tape s steps).pc=18 ∧
      (runFrom (componentProgram .add true) A tape s steps).status=.running ∧
      (runFrom (componentProgram .add true) A tape s steps).naturals 11=0 ∧
      (∀i j,memoryComplex (runFrom (componentProgram .add true) A tape s steps).memory
        out m i.val j.val=roundedMatrixAdd b X Y i j) ∧
      (runFrom (componentProgram .add true) A tape s steps).precision=s.precision ∧
      (runFrom (componentProgram .add true) A tape s steps).usedBits=s.usedBits := by
  obtain ⟨steps,hsteps,hret,hstatus,hflag,hmem,hframe⟩:=component_entry_value .add true
    A tape s b (2*m*m) left right out hpc hs hp hc hl hr ho hleft (fun _=>hright)
    (by intro j hj hdiv;cases hdiv)
  refine ⟨steps,by nlinarith,hret,hstatus,hflag,?_,(component_metadata .add true A tape s steps).1,
    (component_metadata .add true A tape s steps).2⟩
  intro i j
  have hflat:m*i.val+j.val<m*m := by
    have ht:=Nat.mul_le_mul_left m (Nat.succ_le_of_lt i.isLt)
    nlinarith [j.isLt]
  have hre:=hmem (2*(m*i.val+j.val)) (by nlinarith)
  have him:=hmem (2*(m*i.val+j.val)+1) (by nlinarith)
  have hxre:=congrArg Complex.re (hx i j)
  have hxim:=congrArg Complex.im (hx i j)
  have hyre:=congrArg Complex.re (hy i j)
  have hyim:=congrArg Complex.im (hy i j)
  apply Complex.ext
  · change realValue ((runFrom (componentProgram .add true) A tape s steps).memory
      (address out m i.val j.val))=_
    have ha:address out m i.val j.val=out+2*(m*i.val+j.val) := by unfold address;omega
    rw [ha,hre]
    simpa [entryFloat,rightEntry,realOperation,roundedMatrixAdd,roundMatrix,roundComplex,
      memoryComplex,address,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using congrArg (fun x=>realValue (roundBits b x))
        (congrArg₂ (fun x y:ℝ=>x+y) hxre hyre)
  · change realValue ((runFrom (componentProgram .add true) A tape s steps).memory
      (address out m i.val j.val+1))=_
    have ha:address out m i.val j.val+1=out+(2*(m*i.val+j.val)+1) := by unfold address;omega
    rw [ha,him]
    simpa [entryFloat,rightEntry,realOperation,roundedMatrixAdd,roundMatrix,roundComplex,
      memoryComplex,address,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using congrArg (fun x=>realValue (roundBits b x))
        (congrArg₂ (fun x y:ℝ=>x+y) hxim hyim)

#print axioms component_transition_metadata
#print axioms component_metadata
#print axioms component_constant_frame
#print axioms component_add_matrix_return
end SchurFormal.ComponentArithmeticVM
