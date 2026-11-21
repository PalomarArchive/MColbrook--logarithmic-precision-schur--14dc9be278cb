module
public import Schur.MatrixMultiplyOuterBounds
public import Schur.MatrixMultiplyReturn
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.MultiplyVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem initializeMatrixState_sharp_naturals (s : MachineState multiplyProgram) (M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(initializeMatrixState s).naturals r≤M := by
  intro r
  simp only [initializeMatrixState,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem matrix_entry_natural_bounds {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out M : ℕ) (s : MachineState multiplyProgram)
    (hpc:s.pc=0) (hs:s.status=.running) (hb:s.precision=some b)
    (hn:s.naturals 0=n) (ha:s.naturals 3=a)
    (hc:s.naturals 4=c) (ho:s.naturals 5=out)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hcEnd:c+2*n*n≤M) (houtEnd:out+2*n*n≤M) :
    (∀r,(runFrom multiplyProgram A tape s (24*n^3+13*n^2+4*n+5)).naturals r≤M) ∧
    ∀t,t≤24*n^3+13*n^2+4*n+5 → ∀r,
      (runFrom multiplyProgram A tape s t).naturals r≤M^(2^24) := by
  let L:=((24*n+13)*n+4)*n
  let p:=initializeMatrixState s
  let z:=rowsAfter b n a c out 0 p n
  have hnM:n≤M:=by rw [←hn];exact hNat 0
  have hPNat:=initializeMatrixState_sharp_naturals s M hM hNat
  have hReady:=initialize_matrix_ready s b n a c out hs hb hn ha hc ho
  have hZNat:=rowsAfter_sharp_naturals b n a c out 0 n M p hPNat hnM (by omega) hcEnd houtEnd
  have hInit:=initialize_matrix_steps A tape s hpc hs
  have hRows:=rows_steps A tape b n a c out 0 n p hReady (by omega)
  have hToZ:runFrom multiplyProgram A tape s (4+L)=z:=by
    rw [runFrom_add,hInit,hRows]
  constructor
  · rw [matrix_return_steps A tape b n a c out s hpc hs hb hn ha hc ho]
    exact hZNat
  · have hSmall (u:MachineState multiplyProgram) (v:ℕ) (hv:v≤24)
        (hU:∀r,u.naturals r≤M) :
        ∀t,t≤v → ∀r,(runFrom multiplyProgram A tape u t).naturals r≤M^(2^24):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape u M v hM
        (multiply_literal_bound M hM) hU t ht r).trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hv))
    have hFirst:=prefix_naturals_append A tape s p 4 L (M^(2^24))
      hInit (hSmall s 4 (by decide) hNat)
      (rows_prefix_naturals A tape b n a c out 0 n M p hReady hM hPNat
        (by omega) hcEnd houtEnd)
    have hAll:=prefix_naturals_append A tape s z (4+L) 1 (M^(2^24))
      hToZ hFirst (hSmall z 1 (by decide) hZNat)
    have hCost:24*n^3+13*n^2+4*n+5=4+L+1:=by dsimp [L];ring
    rw [hCost]
    exact hAll

theorem matrix_all_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out M : ℕ) (s : MachineState multiplyProgram)
    (hpc:s.pc=0) (hs:s.status=.running) (hb:s.precision=some b)
    (hn:s.naturals 0=n) (ha:s.naturals 3=a)
    (hc:s.naturals 4=c) (ho:s.naturals 5=out)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hcEnd:c+2*n*n≤M) (houtEnd:out+2*n*n≤M) :
    ∀t,∀r,(runFrom multiplyProgram A tape s t).naturals r≤M^(2^24) := by
  have h:=matrix_entry_natural_bounds A tape b n a c out M s
    hpc hs hb hn ha hc ho hM hNat hcEnd houtEnd
  have hRet:(runFrom multiplyProgram A tape s (24*n^3+13*n^2+4*n+5)).pc=80:=by
    rw [matrix_return_steps A tape b n a c out s hpc hs hb hn ha hc ho]
    rfl
  exact runFrom_bound_of_active_return A tape s (24*n^3+13*n^2+4*n+5)
    (M^(2^24)) 80 5 rfl hRet h.2

end SchurFormal.MultiplyVM

