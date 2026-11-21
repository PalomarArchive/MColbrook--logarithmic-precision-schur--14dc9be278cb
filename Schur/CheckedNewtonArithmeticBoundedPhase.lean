module
public import Schur.CheckedNewtonGenericArithmetic
public import Schur.CheckedNewtonArithmeticBoundedCalls
public import Schur.CheckedNewtonNaturalControl
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem generic_arithmetic_stage_return_bounded {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (Y X : Matrix (Fin m) (Fin m) ℂ)
    (hc : NewtonContext s b m ybase rbase ubase xbase scratch N R)
    (hi : StorageInvariant s) (hpc : s.pc=172) (hflag : s.naturals 9=0)
    (hyx : ybase≤xbase)
    (hY : factorMemoryMatrix m s.memory ybase=Y) (hX : factorMemoryMatrix m s.memory xbase=X)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hYcap : ybase+2*m*m+1≤M) (hXcap : xbase+2*m*m+1≤M) :
    ∃steps≤40*m*m+26,
      NewtonGenericArithmeticResult s (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R Y X ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps→∀r,(runFrom newtonProgram A tape s u).naturals r≤M^(2^64) := by
  let p:=addStart s
  have hp:=scanX_to_add A tape s hpc hc.status hc.zero hflag
  have cp:=add_start_context s b m ybase rbase ubase xbase scratch N R hc
  have inp:=arithmetic_start_inputs s b m ybase rbase ubase xbase scratch N R hc
  have pNat:=(arithmetic_start_naturals s M hNat).1
  obtain ⟨ta,hta,fa,pa,va,ma,qNat,qThrough⟩:=add_call_bounded A tape p b ybase xbase Y X
    rfl cp.status cp.precision inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 hyx
    (fun i j=>congrFun (congrFun hY i) j) (fun i j=>congrFun (congrFun hX i) j) M pNat hYcap hXcap
  let q:=runFrom newtonProgram A tape p ta
  have cq:=context_call p q b m ybase rbase ubase xbase scratch N R cp fa
  let z:=halfStart q
  have hz:=add_to_half A tape q pa cq.status cq.zero
  have cz:=half_start_context q b m ybase rbase ubase xbase scratch N R cq
  have inph:=arithmetic_start_inputs q b m ybase rbase ubase xbase scratch N R cq
  have zNat:=(arithmetic_start_naturals q M qNat).2
  obtain ⟨th,hth,fh,ph,vh,mh,outNat,outThrough⟩:=half_call_bounded A tape z b ybase (roundedMatrixAdd b Y X)
    rfl cz.status cz.precision inph.2.2.2.2.1 inph.2.2.2.2.2.1 inph.2.2.2.2.2.2.1
    inph.2.2.2.2.2.2.2.1 inph.2.2.2.2.2.2.2.2 va M zNat hYcap (by omega)
  let out:=runFrom newtonProgram A tape z th
  have toQ : runFrom newtonProgram A tape s (7+ta)=q:=by rw [Operational.runFrom_add,hp]
  have toZ : runFrom newtonProgram A tape s (7+ta+7)=z:=by rw [Operational.runFrom_add,toQ,hz]
  have execution : runFrom newtonProgram A tape s (7+ta+7+th)=out:=by rw [Operational.runFrom_add,toZ]
  refine ⟨7+ta+7+th,by nlinarith,?_,?_,?_⟩
  · rw [execution]
    refine ⟨context_call z out b m ybase rbase ubase xbase scratch N R cz fh,?_,ph,?_,fh.bits.trans fa.bits,?_,?_⟩
    · rw [←execution];exact runFrom_storageInvariant _ A tape s hi _
    · exact (fh.naturals 103 (by decide)).trans (fa.naturals 103 (by decide))
    · funext i j;exact vh i j
    · intro a ha;exact (mh a ha).trans (ma a ha)
  · rw [execution];exact outNat
  · have qBounds:=prefix_naturals_append A tape s p 7 ta (M^(2^64)) hp
      (newton_fixed_prefix A tape s M 7 hM hNat (by decide))
      (fun t ht r=>(qThrough t ht r).trans (Nat.le_self_pow (by decide) M))
    have zBounds:=prefix_naturals_append A tape s q (7+ta) 7 (M^(2^64)) toQ qBounds
      (newton_fixed_prefix A tape q M 7 hM qNat (by decide))
    exact prefix_naturals_append A tape s z (7+ta+7) th (M^(2^64)) toZ zBounds
      (fun t ht r=>(outThrough t ht r).trans (Nat.le_self_pow (by decide) M))

#print axioms generic_arithmetic_stage_return_bounded
end SchurFormal.CheckedNewtonVM
