module
public import Schur.ComponentArithmeticForwardValue
public import Schur.ComponentArithmeticMatrix
public section
namespace SchurFormal.ComponentArithmeticVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem component_add_matrix_return_framed {n cap m:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram .add true)) (b left right out:ℕ)
    (X Y:Matrix (Fin m) (Fin m) ℂ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hc:s.naturals 3=2*m*m) (hl:s.naturals 4=left)
    (hr:s.naturals 5=right) (ho:s.naturals 6=out)
    (hleft:out ≤ left ∨ left+2*m*m ≤ out) (hright:out ≤ right ∨ right+2*m*m ≤ out)
    (hx:∀i j,memoryComplex s.memory left m i.val j.val=X i j)
    (hy:∀i j,memoryComplex s.memory right m i.val j.val=Y i j) :
    ∃steps,steps ≤ 20*m*m+6 ∧
      (runFrom (componentProgram .add true) A tape s steps).pc=18 ∧
      (runFrom (componentProgram .add true) A tape s steps).status=.running ∧
      (runFrom (componentProgram .add true) A tape s steps).naturals 11=0 ∧
      (∀i j,memoryComplex (runFrom (componentProgram .add true) A tape s steps).memory
        out m i.val j.val=roundedMatrixAdd b X Y i j) ∧
      (runFrom (componentProgram .add true) A tape s steps).precision=s.precision ∧
      (runFrom (componentProgram .add true) A tape s steps).usedBits=s.usedBits ∧
      (∀a,a < out ∨ out+2*m*m ≤ a →
        (runFrom (componentProgram .add true) A tape s steps).memory a=s.memory a) := by
  obtain ⟨steps,hsteps,hret,hstatus,hflag,hmem,hframe⟩:=component_entry_value_forward .add true
    A tape s b (2*m*m) left right out hpc hs hp hc hl hr ho hleft (fun _=>hright)
    (by intro j hj hdiv;cases hdiv)
  refine ⟨steps,by nlinarith,hret,hstatus,hflag,?_,(component_metadata .add true A tape s steps).1,
    (component_metadata .add true A tape s steps).2,hframe⟩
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

theorem component_scale_matrix_return_framed {n cap m:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (componentProgram .mul false)) (b left right out:ℕ) (c:ℝ)
    (X:Matrix (Fin m) (Fin m) ℂ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hc:s.naturals 3=2*m*m) (hl:s.naturals 4=left)
    (hr:s.naturals 5=right) (ho:s.naturals 6=out)
    (hleft:out ≤ left ∨ left+2*m*m ≤ out) (hcoef:realValue (s.reals 1)=c)
    (hx:∀i j,memoryComplex s.memory left m i.val j.val=X i j) :
    ∃steps,steps ≤ 20*m*m+6 ∧
      (runFrom (componentProgram .mul false) A tape s steps).pc=18 ∧
      (runFrom (componentProgram .mul false) A tape s steps).status=.running ∧
      (runFrom (componentProgram .mul false) A tape s steps).naturals 11=0 ∧
      (∀i j,memoryComplex (runFrom (componentProgram .mul false) A tape s steps).memory
        out m i.val j.val=roundMatrix b ((c:ℂ) • X) i j) ∧
      (runFrom (componentProgram .mul false) A tape s steps).precision=s.precision ∧
      (runFrom (componentProgram .mul false) A tape s steps).usedBits=s.usedBits ∧
      (∀a,a < out ∨ out+2*m*m ≤ a →
        (runFrom (componentProgram .mul false) A tape s steps).memory a=s.memory a) := by
  obtain ⟨steps,hsteps,hret,hstatus,hflag,hmem,hframe⟩:=component_entry_value_forward .mul false
    A tape s b (2*m*m) left right out hpc hs hp hc hl hr ho hleft (by simp)
    (by intro j hj hdiv;cases hdiv)
  refine ⟨steps,by nlinarith,hret,hstatus,hflag,?_,(component_metadata .mul false A tape s steps).1,
    (component_metadata .mul false A tape s steps).2,hframe⟩
  intro i j
  have hflat:m*i.val+j.val<m*m := by
    have ht:=Nat.mul_le_mul_left m (Nat.succ_le_of_lt i.isLt)
    nlinarith [j.isLt]
  have hre:=hmem (2*(m*i.val+j.val)) (by nlinarith)
  have him:=hmem (2*(m*i.val+j.val)+1) (by nlinarith)
  have hxre:=congrArg Complex.re (hx i j)
  have hxim:=congrArg Complex.im (hx i j)
  apply Complex.ext
  · change realValue ((runFrom (componentProgram .mul false) A tape s steps).memory
      (address out m i.val j.val))=_
    have ha:address out m i.val j.val=out+2*(m*i.val+j.val) := by unfold address;omega
    rw [ha,hre]
    simpa [entryFloat,rightEntry,realOperation,roundMatrix,roundComplex,hcoef,
      memoryComplex,address,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      mul_comm] using congrArg (fun x=>realValue (roundBits b (x*c))) hxre
  · change realValue ((runFrom (componentProgram .mul false) A tape s steps).memory
      (address out m i.val j.val+1))=_
    have ha:address out m i.val j.val+1=out+(2*(m*i.val+j.val)+1) := by unfold address;omega
    rw [ha,him]
    simpa [entryFloat,rightEntry,realOperation,roundMatrix,roundComplex,hcoef,
      memoryComplex,address,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      mul_comm] using congrArg (fun x=>realValue (roundBits b (x*c))) hxim

#print axioms component_add_matrix_return_framed
#print axioms component_scale_matrix_return_framed
end SchurFormal.ComponentArithmeticVM
