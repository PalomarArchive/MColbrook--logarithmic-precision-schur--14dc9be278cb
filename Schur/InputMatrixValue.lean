module
public import Schur.InputMatrixProgram
public import Schur.MatrixMultiplyStorage
public import Schur.MatrixRounding
public section
namespace SchurFormal.InputMatrixVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem inputReal_flat_component {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) (e : Fin 2) :
    inputReal A ((n*i.val+j.val)*2+e.val)=
      if e.val=0 then (A i j).re else (A i j).im := by
  have hn:0<n:=Nat.zero_lt_of_lt i.isLt
  have he:=e.isLt
  have h2 : ((n*i.val+j.val)*2+e.val)/2=n*i.val+j.val:=by omega
  have hParity : ((n*i.val+j.val)*2+e.val)%2=e.val:=by omega
  have hDiv : (n*i.val+j.val)/n=i.val := by
    rw [Nat.mul_add_div hn]
    simp [Nat.div_eq_of_lt j.isLt]
  have hMod : (n*i.val+j.val)%n=j.val := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [inputReal,h2,hDiv,hMod,dif_pos i.isLt,dif_pos j.isLt,hParity]

theorem inputAfter_matrix {n : ℕ} (b : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (s : MachineState inputProgram) (base : ℕ) :
    (fun i j : Fin n=>MultiplyVM.memoryComplex
      (inputAfter b A s (2*n*n) base).memory base n i.val j.val)=roundMatrix b A := by
  funext i j
  have hBounds:=MultiplyVM.address_bounds (base:=base) i.isLt j.isLt
  have hmem (e : Fin 2) :
      (inputAfter b A s (2*n*n) base).memory
        (MultiplyVM.address base n i.val j.val+e.val)=
      roundBits b (if e.val=0 then (A i j).re else (A i j).im) := by
    have he:=e.isLt
    rw [inputAfter_memory,ite_eq_left (by constructor <;> omega)]
    have hAddr : MultiplyVM.address base n i.val j.val+e.val-base=
        (n*i.val+j.val)*2+e.val := by dsimp [MultiplyVM.address];omega
    rw [hAddr,inputReal_flat_component]
  apply Complex.ext
  · exact congrArg realValue (by simpa only [Fin.val_zero,Nat.add_zero,ite_true] using hmem 0)
  · exact congrArg realValue (by norm_num only [Fin.val_one,ite_false,one_ne_zero] at *;exact hmem 1)

theorem input_program_matrix {n cap : ℕ} (b : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap → Bool) (s : MachineState inputProgram) (base : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=2*n*n) (hb : s.naturals 4=base) :
    (fun i j : Fin n=>MultiplyVM.memoryComplex
      (runFrom inputProgram A tape s (10*n*n+3)).memory base n i.val j.val)=roundMatrix b A := by
  have hCost:10*n*n+3=5*(2*n*n)+3:=by ring
  rw [hCost,input_steps A tape s b (2*n*n) base hpc hs hp hc hb]
  exact inputAfter_matrix b A s base

end SchurFormal.InputMatrixVM
