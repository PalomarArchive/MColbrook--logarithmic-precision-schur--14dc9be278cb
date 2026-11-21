module
public import Schur.LocalSplitProgram
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem shift_constants (i : Fin (InitialShiftVM.shiftProgram).literals) :
    splitConstants (shiftBlock.literals i)=(InitialShiftVM.shiftProgram).constants i := by
  change Fin 1 at i
  fin_cases i <;> rfl

theorem newton_constants (i : Fin (CheckedNewtonVM.newtonProgram).literals) :
    splitConstants (newtonBlock.literals i)=(CheckedNewtonVM.newtonProgram).constants i := by
  change Fin 3 at i
  fin_cases i <;> rfl

theorem fillI_constants (i : Fin (FillVM.fillProgram).literals) :
    splitConstants (fillIBlock.literals i)=(FillVM.fillProgram).constants i := by
  change Fin 1 at i
  fin_cases i <;> rfl

theorem diagonalI_constants (i : Fin (StridedFillVM.stridedFillProgram).literals) :
    splitConstants (diagonalIBlock.literals i)=(StridedFillVM.stridedFillProgram).constants i := by
  change Fin 1 at i
  fin_cases i <;> rfl

theorem subtract_constants (i : Fin (ComponentArithmeticVM.componentProgram .sub true).literals) :
    splitConstants (subtractBlock.literals i)=(ComponentArithmeticVM.componentProgram .sub true).constants i := by
  change Fin 1 at i
  fin_cases i <;> rfl

theorem half_constants (i : Fin (ComponentArithmeticVM.componentProgram .mul false).literals) :
    splitConstants (halfBlock.literals i)=(ComponentArithmeticVM.componentProgram .mul false).constants i := by
  change Fin 1 at i
  fin_cases i <;> rfl

theorem scanP_constants (i : Fin (MagnitudeScanVM.scanProgram).literals) :
    splitConstants (scanPBlock.literals i)=(MagnitudeScanVM.scanProgram).constants i := by
  exact Fin.elim0 i

theorem rank_constants (i : Fin (TraceRankControllerVM.rankProgram).literals) :
    splitConstants (rankBlock.literals i)=(TraceRankControllerVM.rankProgram).constants i := by
  change Fin 5 at i
  fin_cases i <;> rfl

theorem sampler_constants (i : Fin (SamplerMatrixVM.matrixProgram).literals) :
    splitConstants (samplerBlock.literals i)=(SamplerMatrixVM.matrixProgram).constants i := by
  change Fin 5 at i
  fin_cases i <;> rfl

theorem fillO_constants (i : Fin (FillVM.fillProgram).literals) :
    splitConstants (fillOBlock.literals i)=(FillVM.fillProgram).constants i := by
  change Fin 1 at i
  fin_cases i <;> rfl

theorem copyO_constants (i : Fin (CopyVM.copyProgram).literals) :
    splitConstants (copyOBlock.literals i)=(CopyVM.copyProgram).constants i := by
  change Fin 1 at i
  fin_cases i <;> rfl

theorem scanO_constants (i : Fin (MagnitudeScanVM.scanProgram).literals) :
    splitConstants (scanOBlock.literals i)=(MagnitudeScanVM.scanProgram).constants i := by
  exact Fin.elim0 i

theorem multiply_constants (i : Fin (MultiplyVM.multiplyProgram).literals) :
    splitConstants (multiplyBlock.literals i)=(MultiplyVM.multiplyProgram).constants i := by
  change Fin 1 at i
  fin_cases i <;> rfl

theorem scanA_constants (i : Fin (MagnitudeScanVM.scanProgram).literals) :
    splitConstants (scanABlock.literals i)=(MagnitudeScanVM.scanProgram).constants i := by
  exact Fin.elim0 i

theorem factor_constants (i : Fin (QRFactorVM.factorProgram).literals) :
    splitConstants (factorBlock.literals i)=(QRFactorVM.factorProgram).constants i := by
  change Fin 2 at i
  fin_cases i <;> rfl

theorem scanU_constants (i : Fin (MagnitudeScanVM.scanProgram).literals) :
    splitConstants (scanUBlock.literals i)=(MagnitudeScanVM.scanProgram).constants i := by
  exact Fin.elim0 i

theorem scanR_constants (i : Fin (MagnitudeScanVM.scanProgram).literals) :
    splitConstants (scanRBlock.literals i)=(MagnitudeScanVM.scanProgram).constants i := by
  exact Fin.elim0 i

theorem adjoint_constants (i : Fin (AdjointVM.adjointProgram).literals) :
    splitConstants (adjointBlock.literals i)=(AdjointVM.adjointProgram).constants i := by
  change Fin 1 at i
  fin_cases i <;> rfl

#print axioms shift_constants
#print axioms newton_constants
#print axioms fillI_constants
#print axioms diagonalI_constants
#print axioms subtract_constants
#print axioms half_constants
#print axioms scanP_constants
#print axioms rank_constants
#print axioms sampler_constants
#print axioms fillO_constants
#print axioms copyO_constants
#print axioms scanO_constants
#print axioms multiply_constants
#print axioms scanA_constants
#print axioms factor_constants
#print axioms scanU_constants
#print axioms scanR_constants
#print axioms adjoint_constants
end SchurFormal.LocalSplitVM
