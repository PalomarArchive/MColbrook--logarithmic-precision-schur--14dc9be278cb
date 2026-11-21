module
public import Schur.InitialFormationArithmeticFrame
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.ComponentArithmeticVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

theorem formation_divide_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b left right out : ℕ) (c : ℝ)
    (X : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=700) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*m*m) (hl : s.naturals 4=left)
    (hr : s.naturals 5=right) (ho : s.naturals 6=out)
    (hleft : out≤left ∨ left+2*m*m≤out) (hcoef : realValue (s.reals 1)=c) (hden:c≠0)
    (hx : ∀i j : Fin m,memoryComplex s.memory left m i.val j.val=X i j) :
    ∃steps≤20*m*m+6,
      let result:=runFrom formationProgram A tape s steps
      FormationCallFrame s result ∧ result.pc=718 ∧ result.usedBits=s.usedBits ∧ result.naturals 11=0 ∧
      (∀i j : Fin m,memoryComplex result.memory out m i.val j.val=roundMatrix b ((((1/c:ℝ):ℂ)) • X) i j) ∧
      ∀a,a<out ∨ out+2*m*m≤a → result.memory a=s.memory a := by
  let e:=formationDivideEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,flag,values,precision,bits⟩:=
    component_divide_matrix_return_forward A tape src b left right out c X
      rfl hs hp hc hl hr ho hleft hcoef hden hx
  have outside:=component_frame_at_return .div false A tape src b (2*m*m) left right out steps
    rfl hs hp hc hl hr ho hleft (by simp) (by intro j hj hdiv;change realValue (s.reals 1)≠0;rw [hcoef];exact hden) pc status
  have frame:=formation_call_transfer e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    18 0 rfl (fun _ h=>h) A tape s steps hpc ⟨pc,status,precision⟩
  refine ⟨steps,hsteps,frame.1,frame.2.1,frame.2.2.2.1.trans bits,?_,?_,?_⟩
  · have h11 : (runFrom formationProgram A tape s steps).naturals 11=
        (runFrom (componentProgram .div false) A tape src steps).naturals 11:=frame.2.2.2.2.2 11
    exact h11.trans flag
  · intro i j
    rw [frame.2.2.1]
    exact values i j
  · intro a ha
    rw [frame.2.2.1]
    exact outside a ha

theorem formation_scale_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b left right out : ℕ) (c : ℝ)
    (X : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=750) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*m*m) (hl : s.naturals 4=left)
    (hr : s.naturals 5=right) (ho : s.naturals 6=out)
    (hleft : out≤left ∨ left+2*m*m≤out) (hcoef : realValue (s.reals 1)=c) 
    (hx : ∀i j : Fin m,memoryComplex s.memory left m i.val j.val=X i j) :
    ∃steps≤20*m*m+6,
      let result:=runFrom formationProgram A tape s steps
      FormationCallFrame s result ∧ result.pc=768 ∧ result.usedBits=s.usedBits ∧ result.naturals 11=0 ∧
      (∀i j : Fin m,memoryComplex result.memory out m i.val j.val=roundMatrix b ((c:ℂ) • X) i j) ∧
      ∀a,a<out ∨ out+2*m*m≤a → result.memory a=s.memory a := by
  let e:=formationScaleEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,flag,values,precision,bits⟩:=
    component_scale_matrix_return_forward A tape src b left right out c X
      rfl hs hp hc hl hr ho hleft hcoef  hx
  have outside:=component_frame_at_return .mul false A tape src b (2*m*m) left right out steps
    rfl hs hp hc hl hr ho hleft (by simp) (by intro j hj hdiv;cases hdiv) pc status
  have frame:=formation_call_transfer e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    18 0 rfl (fun _ h=>h) A tape s steps hpc ⟨pc,status,precision⟩
  refine ⟨steps,hsteps,frame.1,frame.2.1,frame.2.2.2.1.trans bits,?_,?_,?_⟩
  · have h11 : (runFrom formationProgram A tape s steps).naturals 11=
        (runFrom (componentProgram .mul false) A tape src steps).naturals 11:=frame.2.2.2.2.2 11
    exact h11.trans flag
  · intro i j
    rw [frame.2.2.1]
    exact values i j
  · intro a ha
    rw [frame.2.2.1]
    exact outside a ha

theorem formation_add_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b left right out : ℕ)
    (X Y : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=800) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*m*m) (hl : s.naturals 4=left)
    (hr : s.naturals 5=right) (ho : s.naturals 6=out)
    (hleft : out≤left ∨ left+2*m*m≤out) (hright : out≤right ∨ right+2*m*m≤out)
    (hx : ∀i j : Fin m,memoryComplex s.memory left m i.val j.val=X i j)
    (hy : ∀i j : Fin m,memoryComplex s.memory right m i.val j.val=Y i j) :
    ∃steps≤20*m*m+6,
      let result:=runFrom formationProgram A tape s steps
      FormationCallFrame s result ∧ result.pc=818 ∧ result.usedBits=s.usedBits ∧ result.naturals 11=0 ∧
      (∀i j : Fin m,memoryComplex result.memory out m i.val j.val=roundedMatrixAdd b X Y i j) ∧
      ∀a,a<out ∨ out+2*m*m≤a → result.memory a=s.memory a := by
  let e:=formationAddEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,flag,values,precision,bits⟩:=
    component_add_matrix_return_forward A tape src b left right out X Y
      rfl hs hp hc hl hr ho hleft hright hx hy
  have outside:=component_frame_at_return .add true A tape src b (2*m*m) left right out steps
    rfl hs hp hc hl hr ho hleft (fun _=>hright) (by intro j hj hdiv;cases hdiv) pc status
  have frame:=formation_call_transfer e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    18 0 rfl (fun _ h=>h) A tape s steps hpc ⟨pc,status,precision⟩
  refine ⟨steps,hsteps,frame.1,frame.2.1,frame.2.2.2.1.trans bits,?_,?_,?_⟩
  · have h11 : (runFrom formationProgram A tape s steps).naturals 11=
        (runFrom (componentProgram .add true) A tape src steps).naturals 11:=frame.2.2.2.2.2 11
    exact h11.trans flag
  · intro i j
    rw [frame.2.2.1]
    exact values i j
  · intro a ha
    rw [frame.2.2.1]
    exact outside a ha

end SchurFormal.InitialFormationVM
