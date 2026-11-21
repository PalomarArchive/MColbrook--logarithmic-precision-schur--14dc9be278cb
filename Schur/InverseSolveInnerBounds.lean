module
public import Schur.InverseSolveInnerLoop
public import Schur.MatrixMultiplyStorage
public import Schur.QRLinkedLiteralBounds
public import Schur.QRScalarNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem solve_literal_bound (M : ℕ) (hM : 2≤M) : NativeLiteralBound solveProgram M := by
  apply linkedProgram_natural_literal_bound solveShape solveConstants solveFallback solveBlocks M
  · intro pc dst k next hc
    unfold solveFallback at hc
    split at hc <;>cases hc <;>omega
  · intro block hb
    simp only [solveBlocks,List.mem_singleton] at hb
    subst block
    exact InverseDivVM.complexDiv_literal_bound M (by omega)

theorem solve_inner_after_naturals
    (s : MachineState solveProgram) (b width rbase ubase xbase i j k M : ℕ)
    (h : SolveInnerReady s b width rbase ubase xbase i j k)
    (hi : i<width) (hj : j<width) (hk : k<width)
    (hNat : ∀ r,s.naturals r≤M)
    (hr : rbase+2*width*width≤M) (hx : xbase+2*width*width≤M) :
    ∀ r,(solveInnerAfter s b width rbase xbase i j k).naturals r≤M := by
  have flatR:=flatIndex_lt hi hk
  have flatX:=flatIndex_lt hk hj
  have squareEq : 2*width*width=2*(width*width):=by ring
  rw [squareEq] at hr hx
  have hw : width≤M := by rw [←h.context.order];exact hNat 32
  intro r
  by_cases h39 : r=39
  · subst r
    simp only [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded,Function.update_apply]
    simp only [ite_true,Fin.reduceEq,ite_false,h.innerIndex]
    omega
  by_cases h43 : r=43
  · subst r
    simp [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded]
    omega
  by_cases h44 : r=44
  · subst r
    simp [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded]
    omega
  by_cases h46 : r=46
  · subst r
    simp [solveInnerAfter,solveInnerArithmetic,solveInnerLoaded]
    omega
  rw [solve_inner_natural s b width rbase xbase i j k r h39 h43 h44 h46]
  exact hNat r

theorem solve_inner_loop_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase i j k count M : ℕ)
    (h : SolveInnerReady s b width rbase ubase xbase i j k)
    (hi : i<width) (hj : j<width) (hk : k+count≤width)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M)
    (hr : rbase+2*width*width≤M) (hx : xbase+2*width*width≤M) :
    (∀ t,t≤24*count → ∀ r,(runFrom solveProgram A tape s t).naturals r≤M^(2^24)) ∧
      ∀ r,(runFrom solveProgram A tape s (24*count)).naturals r≤M := by
  induction count generalizing s k with
  | zero =>
    constructor
    · intro t ht r
      have ht0 : t=0 :=by omega
      subst t
      exact (hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact hNat
  | succ count ih =>
    let mid:=solveInnerAfter s b width rbase xbase i j k
    have em : runFrom solveProgram A tape s 24=mid:=solve_inner_steps A tape s b width rbase ubase xbase i j k h (by omega)
    have nm : ∀ r,mid.naturals r≤M:=solve_inner_after_naturals s b width rbase ubase xbase i j k M h hi hj (by omega) hNat hr hx
    have next:=ih mid (k+1) (solve_inner_ready s b width rbase ubase xbase i j k h) (by omega) nm
    have first : ∀ t,t≤24 → ∀ r,(runFrom solveProgram A tape s t).naturals r≤M^(2^24):=
      runFrom_prefix_naturals_bound A tape s M 24 hM (solve_literal_bound M hM) hNat
    have all:=prefix_naturals_append A tape s mid 24 (24*count) (M^(2^24)) em first next.1
    constructor
    · intro t ht r
      exact all t (by omega) r
    · rw [show 24*(count+1)=24+24*count by omega,Operational.runFrom_add,em]
      exact next.2

end SchurFormal.InverseSolveVM
