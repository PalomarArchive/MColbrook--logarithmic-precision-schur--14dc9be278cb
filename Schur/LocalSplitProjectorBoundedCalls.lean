module
public import Schur.LocalSplitProjectorControl
public import Schur.ComponentArithmeticSubtractMatrix
public import Schur.ComponentArithmeticForwardMatrix
public import Schur.InitialFormationComponentFrame
public import Schur.LinkedComponentBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/- The value proofs follow the frozen projector call proofs by the rounding_proof
agent. The additional fields use the checked generic native bound wrappers. -/
theorem projector_subtract_bounded_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b left right out : ℕ) (X Y : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=3040) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*m*m) (hl : s.naturals 4=left)
    (hr : s.naturals 5=right) (ho : s.naturals 6=out)
    (hleft : out≤left ∨ left+2*m*m≤out) (hright : out≤right ∨ right+2*m*m≤out)
    (hx : ∀i j,memoryComplex s.memory left m i.val j.val=X i j)
    (hy : ∀i j,memoryComplex s.memory right m i.val j.val=Y i j)
    (M:ℕ) (hNat:∀r,s.naturals r≤M) (hlcap:left+2*m*m+1≤M)
    (hrcap:right+2*m*m+1≤M) (hocap:out+2*m*m+1≤M) :
    ∃steps≤20*m*m+6,
      let result:=runFrom splitProgram A tape s steps
      SplitCallFrame s result ∧ result.pc=3058 ∧
      (∀i j,memoryComplex result.memory out m i.val j.val=roundMatrix b (X-Y) i j) ∧
      (∀a,a<out ∨ out+2*m*m≤a → result.memory a=s.memory a) ∧
      (∀r,result.naturals r≤M) ∧ (∀u,u≤steps→∀r,(runFrom splitProgram A tape s u).naturals r≤M) := by
  let src:=projectState subtractEmbedding.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,_,memory,precision,bits,outside⟩:=
    ComponentArithmeticVM.component_sub_matrix_return_framed A tape src b left right out X Y
      rfl hs hp hc hl hr ho hleft hright hx hy
  have frame:=split_call_frame subtractEmbedding
    (by intro i;rw [subtract_embedding_reals];exact lt_of_lt_of_le i.isLt (by decide))
    (by intro i;rw [subtract_embedding_naturals];exact lt_of_lt_of_le i.isLt (by decide))
    18 0 rfl (fun _ h=>h) A tape s steps hpc ⟨pc,status,precision,bits⟩
  have bounds:=linked_component_arithmetic_natural_bounds .sub true subtractEmbedding (fun _ h=>h)
    A tape s b (2*m*m) left right out steps M hpc hs hp hc hl hr ho status hNat hlcap hrcap hocap
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_,bounds.2,bounds.1⟩
  · intro i j;rw [frame.2.2.1];exact memory i j
  · intro a ha;rw [frame.2.2.1];exact outside a ha

theorem projector_half_bounded_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b base : ℕ) (X : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=3060) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*m*m) (hl : s.naturals 4=base)
    (hr : s.naturals 5=0) (ho : s.naturals 6=base)
    (hcoef : realValue (s.reals 1)=1/2)
    (hx : ∀i j,memoryComplex s.memory base m i.val j.val=X i j)
    (M:ℕ) (hNat:∀r,s.naturals r≤M) (hcap:base+2*m*m+1≤M) :
    ∃steps≤20*m*m+6,
      let result:=runFrom splitProgram A tape s steps
      SplitCallFrame s result ∧ result.pc=3078 ∧
      (∀i j,memoryComplex result.memory base m i.val j.val=roundMatrix b ((1/2:ℂ) • X) i j) ∧
      (∀a,a<base ∨ base+2*m*m≤a → result.memory a=s.memory a) ∧
      (∀r,result.naturals r≤M) ∧ (∀u,u≤steps→∀r,(runFrom splitProgram A tape s u).naturals r≤M) := by
  let src:=projectState halfEmbedding.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,_,memory,precision,bits⟩:=
    ComponentArithmeticVM.component_scale_matrix_return_forward A tape src b base 0 base (1/2) X
      rfl hs hp hc hl hr ho (Or.inl le_rfl) hcoef hx
  have frame:=split_call_frame halfEmbedding
    (by intro i;rw [half_embedding_reals];exact lt_of_lt_of_le i.isLt (by decide))
    (by intro i;rw [half_embedding_naturals];exact lt_of_lt_of_le i.isLt (by decide))
    18 0 rfl (fun _ h=>h) A tape s steps hpc ⟨pc,status,precision,bits⟩
  have outside:=InitialFormationVM.component_all_paths_outside_at_return .mul false A tape src b (2*m*m) base 0 base steps
    rfl hs hp hc hl hr ho pc status
  have bounds:=linked_component_arithmetic_natural_bounds .mul false halfEmbedding (fun _ h=>h)
    A tape s b (2*m*m) base 0 base steps M hpc hs hp hc hl hr ho status hNat hcap (by omega) hcap
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_,bounds.2,bounds.1⟩
  · intro i j;rw [frame.2.2.1];simpa using memory i j
  · intro a ha;rw [frame.2.2.1];exact outside a ha

#print axioms projector_subtract_bounded_call
#print axioms projector_half_bounded_call
end SchurFormal.LocalSplitVM
