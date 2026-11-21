module
public import Schur.QRFactorKernel
public import Schur.InverseSolveKernel
public section
namespace SchurFormal.InverseQRVM
open SchurFormal.Operational SchurFormal.QRFactorVM SchurFormal.InverseSolveVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The full inverse preserves separate R and LEFT U buffers for the prescribed
component guards. Native64..69 hold order,input,R,U,inverse,scratch. Native79
is the exceptional flag. Source subroutines use only the lower native banks. -/
@[expose] def inverseShape : ProgramShape:=⟨32,93,2100,2⟩
instance inverseShape_reals : NeZero inverseShape.realRegisters:=⟨by decide⟩
instance inverseShape_literals : NeZero inverseShape.literals:=⟨by decide⟩
@[expose] def inverseConstants (i : Fin 2) : ℚ:=if i=0 then 0 else 1

@[expose] def inverseFactor : FiniteBlock inverseShape where
  source:=factorProgram
  reals:=labelOffset 0 (by decide)
  naturals:=labelOffset 0 (by decide)
  labels:=labelOffset 100 (by decide)
  literals:=labelOffset 0 (by decide)
  returnLabel:=1500
  returnBase:=0
  returnCode:=factor_code_1500
  continuation:=1601

@[expose] def inverseSolve : FiniteBlock inverseShape where
  source:=solveProgram
  reals:=labelOffset 0 (by decide)
  naturals:=labelOffset 0 (by decide)
  labels:=labelOffset 1700 (by decide)
  literals:=labelOffset 0 (by decide)
  returnLabel:=300
  returnBase:=0
  returnCode:=solve_control_code 300 (by unfold SolveControl;omega)
  continuation:=2001

@[expose] def inverseBlocks : List (FiniteBlock inverseShape):=[inverseFactor,inverseSolve]
@[expose] def inverseFallback (pc : Fin 2101) : ShapeCode inverseShape:=
  match pc.val with
  | 0=>.natural 76 0 1
  | 1=>.natural 77 1 2
  | 2=>.natural 79 0 3
  | 3=>.naturalArithmetic .add 48 64 76 4
  | 4=>.naturalArithmetic .add 49 65 76 5
  | 5=>.naturalArithmetic .add 50 66 76 6
  | 6=>.naturalArithmetic .add 51 67 76 7
  | 7=>.naturalArithmetic .add 52 69 76 100
  | 1601=>.naturalLess 63 77 1602 2090
  | 1602=>.naturalArithmetic .add 32 64 76 1603
  | 1603=>.naturalArithmetic .add 33 66 76 1604
  | 1604=>.naturalArithmetic .add 34 67 76 1605
  | 1605=>.naturalArithmetic .add 35 68 76 1700
  | 2001=>.naturalArithmetic .add 79 47 76 2100
  | 2090=>.natural 79 1 2100
  | _=>.halt 0
@[expose] def inverseProgram : Program:=linkedProgram inverseShape inverseConstants inverseFallback inverseBlocks
instance inverseProgram_reals : NeZero inverseProgram.realRegisters:=⟨by decide⟩
instance inverseProgram_literals : NeZero inverseProgram.literals:=⟨by decide⟩

@[expose] def inverseFactorEmbedding : SubroutineEmbedding factorProgram inverseProgram := by
  exact @finiteBlockEmbedding inverseShape inverseConstants inverseFallback [] [inverseSolve] inverseFactor
    (by intro i;fin_cases i<;>rfl) (by intro a ha;simp at ha)

@[expose] def inverseSolveEmbedding : SubroutineEmbedding solveProgram inverseProgram := by
  exact @finiteBlockEmbedding inverseShape inverseConstants inverseFallback [inverseFactor] [] inverseSolve
    (by intro i;fin_cases i<;>rfl) (by
      intro a ha
      simp only [List.append_nil,List.mem_singleton] at ha
      subst a
      intro i j h
      have hv:=congrArg Fin.val h
      have hi:=i.isLt
      have hj:=j.isLt
      change 100+i.val=1700+j.val at hv
      change i.val<1501 at hi
      change j.val<301 at hj
      omega)

end SchurFormal.InverseQRVM
