module
public import Schur.CheckedNewtonCalls
public import Schur.ComponentArithmeticFramedMatrix
public import Schur.LinkedComponentBounds
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.ComponentArithmeticVM
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem add_call_bounded {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase xbase : ℕ)
    (Y X : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=2400) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*m*m) (hy : s.naturals 4=ybase)
    (hx : s.naturals 5=xbase) (hout : s.naturals 6=ybase) (hyx : ybase ≤ xbase)
    (hY : ∀i j,memoryComplex s.memory ybase m i.val j.val=Y i j)
    (hX : ∀i j,memoryComplex s.memory xbase m i.val j.val=X i j)
    (M : ℕ) (hNat : ∀r,s.naturals r≤M)
    (hYcap : ybase+2*m*m+1≤M) (hXcap : xbase+2*m*m+1≤M) :
    ∃steps,steps ≤ 20*m*m+6 ∧ NewtonCallFrame s (runFrom newtonProgram A tape s steps) ∧
      (runFrom newtonProgram A tape s steps).pc=2418 ∧
      (∀i j,memoryComplex (runFrom newtonProgram A tape s steps).memory ybase m i.val j.val=
        roundedMatrixAdd b Y X i j) ∧
      (∀a,a < ybase ∨ ybase+2*m*m ≤ a →
        (runFrom newtonProgram A tape s steps).memory a=s.memory a) ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom newtonProgram A tape s u).naturals r≤M) := by
  let e := addBlockEmbedding
  let u := projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,hret,hstatus,hflag,hvalue,hprec,hbits,houtside⟩ :=
    component_add_matrix_return_framed A tape u b ybase xbase ybase Y X rfl hs hp hc hy hx hout
      (Or.inl le_rfl) (Or.inl hyx) hY hX
  have hLowR : ∀i,(e.reals i).val < 32 := by
    intro i
    change 0+i.val < 32
    have hi := i.isLt
    change i.val < 4 at hi
    omega
  have hLowN : ∀i,(e.naturals i).val < 96 := by
    intro i
    change 0+i.val < 96
    have hi := i.isLt
    change i.val < 12 at hi
    omega
  have hcall := call_frame e hLowR hLowN 18 0 rfl (fun _ h=>h) A tape s steps hpc
    ⟨hret,hstatus,hprec,hbits⟩
  have bounds:=linked_component_arithmetic_natural_bounds .add true e (fun _ h=>h)
    A tape s b (2*m*m) ybase xbase ybase steps M hpc hs hp hc hy hx hout hstatus hNat hYcap hXcap hYcap
  refine ⟨steps,hsteps,hcall.1,hcall.2.1,?_,?_,bounds.2,bounds.1⟩
  · rw [hcall.2.2.1]
    exact hvalue
  · intro a ha
    rw [hcall.2.2.1]
    exact houtside a ha

theorem half_call_bounded {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase : ℕ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=2430) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*m*m) (hy : s.naturals 4=ybase)
    (hr : s.naturals 5=0) (hout : s.naturals 6=ybase)
    (hcoef : realValue (s.reals 1)=1/2)
    (hY : ∀i j,memoryComplex s.memory ybase m i.val j.val=Y i j)
    (M : ℕ) (hNat : ∀r,s.naturals r≤M)
    (hYcap : ybase+2*m*m+1≤M) (hZeroCap : 2*m*m+1≤M) :
    ∃steps,steps ≤ 20*m*m+6 ∧ NewtonCallFrame s (runFrom newtonProgram A tape s steps) ∧
      (runFrom newtonProgram A tape s steps).pc=2448 ∧
      (∀i j,memoryComplex (runFrom newtonProgram A tape s steps).memory ybase m i.val j.val=
        roundMatrix b ((1/2:ℂ) • Y) i j) ∧
      (∀a,a < ybase ∨ ybase+2*m*m ≤ a →
        (runFrom newtonProgram A tape s steps).memory a=s.memory a) ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom newtonProgram A tape s u).naturals r≤M) := by
  let e := halfBlockEmbedding
  let u := projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,hret,hstatus,hflag,hvalue,hprec,hbits,houtside⟩ :=
    component_scale_matrix_return_framed A tape u b ybase 0 ybase (1/2) Y rfl hs hp hc hy hr hout
      (Or.inl le_rfl) hcoef hY
  have hLowR : ∀i,(e.reals i).val < 32 := by
    intro i
    change 0+i.val < 32
    have hi := i.isLt
    change i.val < 4 at hi
    omega
  have hLowN : ∀i,(e.naturals i).val < 96 := by
    intro i
    change 0+i.val < 96
    have hi := i.isLt
    change i.val < 12 at hi
    omega
  have hcall := call_frame e hLowR hLowN 18 0 rfl (fun _ h=>h) A tape s steps hpc
    ⟨hret,hstatus,hprec,hbits⟩
  have bounds:=linked_component_arithmetic_natural_bounds .mul false e (fun _ h=>h)
    A tape s b (2*m*m) ybase 0 ybase steps M hpc hs hp hc hy hr hout hstatus hNat hYcap (by simpa only [Nat.zero_add] using hZeroCap) hYcap
  refine ⟨steps,hsteps,hcall.1,hcall.2.1,?_,?_,bounds.2,bounds.1⟩
  · rw [hcall.2.2.1]
    have heq : ((1/2:ℝ):ℂ)=(1/2:ℂ) := by norm_num
    simpa only [heq] using hvalue
  · intro a ha
    rw [hcall.2.2.1]
    exact houtside a ha

#print axioms add_call_bounded
#print axioms half_call_bounded
end SchurFormal.CheckedNewtonVM
