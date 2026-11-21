module
public import Schur.MatrixMagnitudeExecution
public import Schur.MatrixMagnitudeBounds
public import Schur.MatrixMultiplyProgram
public section
namespace SchurFormal.MagnitudeScanVM
open SchurFormal.Operational SchurFormal.MultiplyVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem sliceSafe_matrix_iff {m : ℕ}
    (s : MachineState scanProgram) (base : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hlo : realValue (s.reals 0) = -(R^100/4))
    (hhi : realValue (s.reals 1)=R^100/4)
    (hmem : ∀i j,memoryComplex s.memory base m i.val j.val=C i j) :
    SliceSafe s base 0 (2*m*m) ↔ matrixMagnitudeSafe R C := by
  constructor
  · intro hs i j
    have hflat : m*i.val+j.val<m*m := by
      have ht:=Nat.mul_le_mul_left m (Nat.succ_le_of_lt i.isLt)
      nlinarith [j.isLt]
    have hr:=hs (2*(m*i.val+j.val)) (by omega) (by nlinarith)
    have hi:=hs (2*(m*i.val+j.val)+1) (by omega) (by nlinarith)
    have hre : realValue (s.memory (address base m i.val j.val))=(C i j).re :=
      congrArg Complex.re (hmem i j)
    have him : realValue (s.memory (address base m i.val j.val+1))=(C i j).im :=
      congrArg Complex.im (hmem i j)
    have ha:base+2*(m*i.val+j.val)=address base m i.val j.val := by unfold address;omega
    have hai:base+(2*(m*i.val+j.val)+1)=address base m i.val j.val+1 := by unfold address;omega
    rw [ha,hlo,hhi,hre] at hr
    rw [hai,hlo,hhi,him] at hi
    exact ⟨abs_lt.mpr hr,abs_lt.mpr hi⟩
  · intro hC q hq0 hq
    have hm : 0<m := by
      by_contra hh
      have hz:m=0 := by omega
      simp [hz] at hq
    let row:=q/2/m
    let col:=q/2%m
    let part:=q%2
    have hflat:q/2<m*m := by rw [Nat.mul_assoc] at hq;omega
    have hrow:row<m := (Nat.div_lt_iff_lt_mul hm).mpr hflat
    have hcol:col<m := Nat.mod_lt _ hm
    have hfEq:m*row+col=q/2 := Nat.div_add_mod (q/2) m
    have hqEq:2*(q/2)+part=q := Nat.div_add_mod q 2
    have haddr:base+q=address base m row col+part := by unfold address;rw [hfEq];omega
    have hpart:part<2 := Nat.mod_lt q (by omega)
    have hre : realValue (s.memory (address base m row col))=(C ⟨row,hrow⟩ ⟨col,hcol⟩).re :=
      congrArg Complex.re (hmem ⟨row,hrow⟩ ⟨col,hcol⟩)
    have him : realValue (s.memory (address base m row col+1))=(C ⟨row,hrow⟩ ⟨col,hcol⟩).im :=
      congrArg Complex.im (hmem ⟨row,hrow⟩ ⟨col,hcol⟩)
    have hentry:=hC ⟨row,hrow⟩ ⟨col,hcol⟩
    rcases show part=0 ∨ part=1 by omega with h0 | h1
    · rw [haddr,h0,Nat.add_zero,hre,hlo,hhi]
      exact abs_lt.mp hentry.1
    · rw [haddr,h1,him,hlo,hhi]
      exact abs_lt.mp hentry.2

theorem scan_matrix_return {n cap m : ℕ}
    (input : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState scanProgram) (base : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hpc:s.pc=0) (hs:s.status=.running)
    (hc:s.naturals 3=2*m*m) (hb:s.naturals 4=base)
    (hlo : realValue (s.reals 0) = -(R^100/4))
    (hhi : realValue (s.reals 1)=R^100/4)
    (hmem : ∀i j,memoryComplex s.memory base m i.val j.val=C i j) :
    ∃steps,steps ≤ 12*m*m+5 ∧
      (runFrom scanProgram input tape s steps).pc=12 ∧
      (runFrom scanProgram input tape s steps).status=.running ∧
      (runFrom scanProgram input tape s steps).naturals 9=
        (if matrixMagnitudeSafe R C then 0 else 1) ∧
      (runFrom scanProgram input tape s steps).memory=s.memory ∧
      (runFrom scanProgram input tape s steps).precision=s.precision ∧
      (runFrom scanProgram input tape s steps).usedBits=s.usedBits ∧
      (∀i<steps,(runFrom scanProgram input tape s i).pc ≠ 12) := by
  obtain ⟨steps,hsteps,hret,hstatus,hflag⟩:=scan_entry_return input tape s (2*m*m) base hpc hs hc hb
  have heq:SliceSafe s base 0 (2*m*m)=matrixMagnitudeSafe R C :=
    propext (sliceSafe_matrix_iff s base R C hlo hhi hmem)
  have hmeta:=scan_metadata input tape s steps
  refine ⟨steps,by nlinarith,hret,hstatus,?_,hmeta.1,hmeta.2.1,hmeta.2.2,?_⟩
  · simpa only [heq] using hflag
  · exact runFrom_prefix_avoids_halt input tape s steps hstatus 12 0 rfl

#print axioms sliceSafe_matrix_iff
#print axioms scan_matrix_return
end SchurFormal.MagnitudeScanVM
