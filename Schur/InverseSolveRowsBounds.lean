module
public import Schur.InverseSolveRowBounds
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem solve_rows_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b width rbase ubase xbase remaining M : ℕ) (j : Fin width)
    (hbound : remaining≤width) (ready : SolveRowsReady s b width rbase ubase xbase j remaining)
    (hM : 2≤M) (hNat : ∀ a,s.naturals a≤M)
    (hR : rbase+2*width*width≤M) (hU : ubase+2*width*width≤M) (hX : xbase+2*width*width≤M) :
    ∃ steps≤(24*width+44)*remaining,
      let out:=runFrom solveProgram A tape s steps
      ((SolveRowsReady out b width rbase ubase xbase j 0 ∧ out.usedBits=s.usedBits) ∨ SolveStopped s out b) ∧
      (∀ t,t≤steps → ∀ r,(runFrom solveProgram A tape s t).naturals r≤M^(2^24)) ∧
      (∀ r,out.naturals r≤M) := by
  induction remaining generalizing s with
  | zero =>
    refine ⟨0,by omega,Or.inl ⟨ready,rfl⟩,?_,hNat⟩
    intro t ht r
    have ht0 : t=0:=by omega
    subst t
    exact (hNat r).trans (Nat.le_self_pow (by decide) M)
  | succ remaining ih =>
    let i : Fin width:=⟨remaining,by omega⟩
    obtain ⟨first,hfirst,outcome,firstPre,nmid⟩:=solve_row_natural_bounds A tape s b width rbase ubase xbase M i j ready hM hNat hR hU hX
    let mid:=runFrom solveProgram A tape s first
    rcases outcome with normal | failed
    · obtain ⟨rest,hrest,result,restPre,nout⟩:=ih mid (by omega) normal.1 nmid
      refine ⟨first+rest,?_,?_,?_,?_⟩
      · have hsub : width-(i.val+1)≤width:=Nat.sub_le _ _
        rw [Nat.mul_succ]
        omega
      · rw [runFrom_add]
        rcases result with good | bad
        · exact Or.inl ⟨good.1,good.2.trans normal.2⟩
        · exact Or.inr ⟨bad.status,bad.precision,bad.pc,bad.flag,bad.bits.trans normal.2⟩
      · exact prefix_naturals_append A tape s mid first rest (M^(2^24)) rfl firstPre restPre
      · rw [runFrom_add]
        exact nout
    · refine ⟨first,?_,Or.inr failed,firstPre,nmid⟩
      have hsub : width-(i.val+1)≤width:=Nat.sub_le _ _
      rw [Nat.mul_succ]
      omega

end SchurFormal.InverseSolveVM
