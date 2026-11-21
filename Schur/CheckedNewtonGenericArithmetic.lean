module
public import Schur.CheckedNewtonArithmeticPhases
public import Schur.CheckedNewtonArithmeticCalls
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

structure NewtonGenericArithmeticResult (s t : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (Y X : Matrix (Fin m) (Fin m) ℂ) : Prop where
  context : NewtonContext t b m ybase rbase ubase xbase scratch N R
  storage : StorageInvariant t
  pc : t.pc=2448
  iteration : t.naturals 103=s.naturals 103
  bits : t.usedBits=s.usedBits
  yMatrix : factorMemoryMatrix m t.memory ybase=roundMatrix b ((1/2:ℂ) • roundedMatrixAdd b Y X)
  memory : ∀a,a<ybase ∨ ybase+2*m*m≤a→t.memory a=s.memory a

theorem generic_arithmetic_stage_return {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (Y X : Matrix (Fin m) (Fin m) ℂ)
    (hc : NewtonContext s b m ybase rbase ubase xbase scratch N R)
    (hi : StorageInvariant s) (hpc : s.pc=172) (hflag : s.naturals 9=0)
    (hyx : ybase≤xbase)
    (hY : factorMemoryMatrix m s.memory ybase=Y)
    (hX : factorMemoryMatrix m s.memory xbase=X) :
    ∃steps,steps≤40*m*m+26 ∧ NewtonGenericArithmeticResult s (runFrom newtonProgram A tape s steps)
      b m ybase rbase ubase xbase scratch N R Y X := by
  let p := addStart s
  have hp := scanX_to_add A tape s hpc hc.status hc.zero hflag
  have cp := add_start_context s b m ybase rbase ubase xbase scratch N R hc
  have inp := arithmetic_start_inputs s b m ybase rbase ubase xbase scratch N R hc
  obtain ⟨ta,hta,fa,pa,va,ma⟩ := add_call A tape p b ybase xbase Y X
    rfl cp.status cp.precision inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 hyx
    (fun i j=>congrFun (congrFun hY i) j) (fun i j=>congrFun (congrFun hX i) j)
  let q := runFrom newtonProgram A tape p ta
  have cq := context_call p q b m ybase rbase ubase xbase scratch N R cp fa
  let z := halfStart q
  have hz := add_to_half A tape q pa cq.status cq.zero
  have cz := half_start_context q b m ybase rbase ubase xbase scratch N R cq
  have inph := arithmetic_start_inputs q b m ybase rbase ubase xbase scratch N R cq
  obtain ⟨th,hth,fh,ph,vh,mh⟩ := half_call A tape z b ybase (roundedMatrixAdd b Y X)
    rfl cz.status cz.precision inph.2.2.2.2.1 inph.2.2.2.2.2.1 inph.2.2.2.2.2.2.1
    inph.2.2.2.2.2.2.2.1 inph.2.2.2.2.2.2.2.2 va
  let out := runFrom newtonProgram A tape z th
  have hRun : runFrom newtonProgram A tape s (7+ta+7+th)=out := by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,hp,hz]
  refine ⟨7+ta+7+th,by nlinarith,?_⟩
  rw [hRun]
  refine ⟨context_call z out b m ybase rbase ubase xbase scratch N R cz fh,
    ?_,ph,?_,fh.bits.trans fa.bits,?_,?_⟩
  · rw [←hRun]
    exact runFrom_storageInvariant _ A tape s hi _
  · exact (fh.naturals 103 (by decide)).trans (fa.naturals 103 (by decide))
  · funext i j
    exact vh i j
  · intro a ha
    exact (mh a ha).trans (ma a ha)

#print axioms generic_arithmetic_stage_return
end SchurFormal.CheckedNewtonVM


