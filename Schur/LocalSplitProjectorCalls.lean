module
public import Schur.LocalSplitProjectorControl
public import Schur.ComponentArithmeticSubtractMatrix
public import Schur.ComponentArithmeticForwardMatrix
public import Schur.InitialFormationComponentFrame
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem projector_fill_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b count base : ℕ)
    (hpc : s.pc=3000) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=count) (hb : s.naturals 4=base) :
    let result:=runFrom splitProgram A tape s (4*count+3)
    SplitCallFrame s result ∧ result.pc=3010 ∧
      ∀a,result.memory a=if base≤a ∧ a<base+count then s.reals 0 else s.memory a := by
  let src:=projectState fillIEmbedding.toRegisterEmbedding 0 s
  have execution:=FillVM.fill_steps A tape src count base rfl hs hc hb
  have metadata:=FillVM.fillAfter_frame src count base
  have frame:=split_call_frame fillIEmbedding
    (by intro i;rw [fillI_embedding_reals];exact lt_of_lt_of_le i.isLt (by decide))
    (by intro i;rw [fillI_embedding_naturals];exact lt_of_lt_of_le i.isLt (by decide))
    10 4 rfl (fun _ h=>h) A tape s (4*count+3) hpc
    (by dsimp only;rw [execution];exact ⟨metadata.1,metadata.2.2.2.trans hs,metadata.2.1,metadata.2.2.1⟩)
  refine ⟨frame.1,frame.2.1,?_⟩
  intro a
  rw [frame.2.2.1,FillVM.fill_program_memory A tape src count base rfl hs hc hb a]
  rfl

theorem projector_diagonal_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b m base : ℕ)
    (hpc : s.pc=3020) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=m) (hb : s.naturals 4=base) (hstride : s.naturals 5=2*(m+1)) :
    let result:=runFrom splitProgram A tape s (5*m+3)
    SplitCallFrame s result ∧ result.pc=3030 ∧
      ∀a,result.memory a=if ∃j,j<m ∧ a=base+2*(m+1)*j then s.reals 0 else s.memory a := by
  let src:=projectState diagonalIEmbedding.toRegisterEmbedding 0 s
  have execution:=StridedFillVM.fill_steps A tape src m base (2*(m+1)) rfl hs hc hb hstride
  have metadata:=StridedFillVM.fillAfter_frame src m base (2*(m+1))
  have frame:=split_call_frame diagonalIEmbedding
    (by intro i;rw [diagonalI_embedding_reals];exact lt_of_lt_of_le i.isLt (by decide))
    (by intro i;rw [diagonalI_embedding_naturals];exact lt_of_lt_of_le i.isLt (by decide))
    10 4 rfl (fun _ h=>h) A tape s (5*m+3) hpc
    (by dsimp only;rw [execution];exact ⟨metadata.1,metadata.2.2.2.trans hs,metadata.2.1,metadata.2.2.1⟩)
  refine ⟨frame.1,frame.2.1,?_⟩
  intro a
  rw [frame.2.2.1,StridedFillVM.fill_program_memory A tape src m base (2*(m+1)) rfl hs hc hb hstride a]
  rfl

theorem projector_subtract_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b left right out : ℕ) (X Y : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=3040) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*m*m) (hl : s.naturals 4=left)
    (hr : s.naturals 5=right) (ho : s.naturals 6=out)
    (hleft : out≤left ∨ left+2*m*m≤out) (hright : out≤right ∨ right+2*m*m≤out)
    (hx : ∀i j,memoryComplex s.memory left m i.val j.val=X i j)
    (hy : ∀i j,memoryComplex s.memory right m i.val j.val=Y i j) :
    ∃steps≤20*m*m+6,
      let result:=runFrom splitProgram A tape s steps
      SplitCallFrame s result ∧ result.pc=3058 ∧
      (∀i j,memoryComplex result.memory out m i.val j.val=roundMatrix b (X-Y) i j) ∧
      ∀a,a<out ∨ out+2*m*m≤a → result.memory a=s.memory a := by
  let src:=projectState subtractEmbedding.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,_,memory,precision,bits,outside⟩:=
    ComponentArithmeticVM.component_sub_matrix_return_framed A tape src b left right out X Y
      rfl hs hp hc hl hr ho hleft hright hx hy
  have frame:=split_call_frame subtractEmbedding
    (by intro i;rw [subtract_embedding_reals];exact lt_of_lt_of_le i.isLt (by decide))
    (by intro i;rw [subtract_embedding_naturals];exact lt_of_lt_of_le i.isLt (by decide))
    18 0 rfl (fun _ h=>h) A tape s steps hpc ⟨pc,status,precision,bits⟩
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_⟩
  · intro i j;rw [frame.2.2.1];exact memory i j
  · intro a ha;rw [frame.2.2.1];exact outside a ha

theorem projector_half_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b base : ℕ) (X : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=3060) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*m*m) (hl : s.naturals 4=base)
    (hr : s.naturals 5=0) (ho : s.naturals 6=base)
    (hcoef : realValue (s.reals 1)=1/2)
    (hx : ∀i j,memoryComplex s.memory base m i.val j.val=X i j) :
    ∃steps≤20*m*m+6,
      let result:=runFrom splitProgram A tape s steps
      SplitCallFrame s result ∧ result.pc=3078 ∧
      (∀i j,memoryComplex result.memory base m i.val j.val=roundMatrix b ((1/2:ℂ) • X) i j) ∧
      ∀a,a<base ∨ base+2*m*m≤a → result.memory a=s.memory a := by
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
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_⟩
  · intro i j;rw [frame.2.2.1];simpa using memory i j
  · intro a ha;rw [frame.2.2.1];exact outside a ha

end SchurFormal.LocalSplitVM
