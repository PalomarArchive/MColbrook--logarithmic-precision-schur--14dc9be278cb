module
public import Schur.InputMatrixValue
public import Schur.InputMatrixBounds
public import Schur.SamplerMatrixRefinement
public import Schur.SamplerMatrixNaturalBounds
public import Schur.ComponentArithmeticForwardMatrix
public import Schur.ComponentArithmeticBounds
public import Schur.QRSubroutineCall
public import Schur.QRStorageFrame
public import Schur.FormationFinal
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

/-! Selected precision and cached constants are supplied by the caller.
The operation order is input rounding, Gaussian sampling, rounded division
by RN(sqrt(n)), rounded multiplication by gamma, then rounded addition. -/
@[expose] def formationShape : ProgramShape:=⟨64,189,900,5⟩
instance formationShape_reals : NeZero formationShape.realRegisters:=⟨by decide⟩
instance formationShape_literals : NeZero formationShape.literals:=⟨by decide⟩
@[expose] def formationConstants : Fin 5→ℚ:=SamplerEntryVM.cachedEntryProgram.constants

@[expose] def makeFormationBlock (P : Program) (start : ℕ)
    (hL : start+(P.extraLabels+1)≤901) (ret : Fin (P.extraLabels+1))
    (base : Fin (P.extraNaturals+3)) (hret : P.code ret=.halt base) (next : Fin 901)
    (hR : P.realRegisters≤64) (hN : P.extraNaturals+3≤64) (hC : P.literals≤5) :
    FiniteBlock formationShape where
  source:=P
  reals:=labelOffset 0 (by change 0+P.realRegisters≤64;omega)
  naturals:=labelOffset 0 (by change 0+(P.extraNaturals+3)≤192;omega)
  labels:=labelOffset start hL
  literals:=labelOffset 0 (by change 0+P.literals≤5;omega)
  returnLabel:=ret
  returnBase:=base
  returnCode:=hret
  continuation:=next

@[expose] def formationInputBlock : FiniteBlock formationShape:=
  makeFormationBlock InputMatrixVM.inputProgram 100 (by decide) 10 4 rfl 111 (by decide) (by decide) (by decide)
@[expose] def formationSampleBlock : FiniteBlock formationShape:=
  makeFormationBlock SamplerMatrixVM.matrixProgram 200 (by decide) 449 0
    SamplerMatrixVM.matrix_program_return 650 (by decide) (by decide) (by decide)
@[expose] def formationDivideBlock : FiniteBlock formationShape:=
  makeFormationBlock (ComponentArithmeticVM.componentProgram .div false) 700 (by decide) 18 0 rfl 719
    (by decide) (by decide) (by decide)
@[expose] def formationScaleBlock : FiniteBlock formationShape:=
  makeFormationBlock (ComponentArithmeticVM.componentProgram .mul false) 750 (by decide) 18 0 rfl 769
    (by decide) (by decide) (by decide)
@[expose] def formationAddBlock : FiniteBlock formationShape:=
  makeFormationBlock (ComponentArithmeticVM.componentProgram .add true) 800 (by decide) 18 0 rfl 819
    (by decide) (by decide) (by decide)

@[expose] def formationBlocks : List (FiniteBlock formationShape):=
  [formationInputBlock,formationSampleBlock,formationDivideBlock,formationScaleBlock,formationAddBlock]

@[expose] def formationFallback (pc : Fin 901) : ShapeCode formationShape:=
  match pc.val with
  | 0=>.natural 140 0 1
  | 1=>.natural 141 1 2
  | 2=>.natural 142 2 3
  | 3=>.natural 143 0 4
  | 4=>.natural 137 0 5
  | 5=>.naturalArithmetic .mul 138 128 128 6
  | 6=>.naturalArithmetic .mul 139 138 142 7
  | 7=>.naturalArithmetic .add 3 139 140 8
  | 8=>.naturalArithmetic .add 4 129 140 100
  | 111=>.naturalArithmetic .add 3 133 140 112
  | 112=>.naturalArithmetic .add 4 134 140 113
  | 113=>.naturalArithmetic .add 5 135 140 114
  | 114=>.naturalArithmetic .add 6 138 140 115
  | 115=>.naturalArithmetic .add 7 130 140 116
  | 116=>.naturalArithmetic .add 8 137 140 117
  | 117=>.naturalArithmetic .add 9 136 140 118
  | 118=>.copy 13 33 119
  | 119=>.copy 22 34 200
  | 650=>.naturalArithmetic .add 137 8 140 651
  | 651=>.naturalLess 15 141 652 880
  | 652=>.castNatural 35 128 653
  | 653=>.squareRoot 35 35 654
  | 654=>.literal 0 0 655
  | 655=>.equal 35 0 880 656
  | 656=>.copy 1 35 657
  | 657=>.naturalArithmetic .add 3 139 140 658
  | 658=>.naturalArithmetic .add 4 130 140 659
  | 659=>.naturalArithmetic .add 5 140 140 660
  | 660=>.naturalArithmetic .add 6 131 140 700
  | 719=>.naturalLess 11 141 720 880
  | 720=>.copy 1 32 721
  | 721=>.naturalArithmetic .add 3 139 140 722
  | 722=>.naturalArithmetic .add 4 131 140 723
  | 723=>.naturalArithmetic .add 5 140 140 724
  | 724=>.naturalArithmetic .add 6 131 140 750
  | 769=>.naturalArithmetic .add 3 139 140 770
  | 770=>.naturalArithmetic .add 4 129 140 771
  | 771=>.naturalArithmetic .add 5 131 140 772
  | 772=>.naturalArithmetic .add 6 132 140 800
  | 819=>.jump 900
  | 880=>.natural 143 1 900
  | _=>.halt 0

@[expose] def formationProgram : Program:=linkedProgram formationShape formationConstants formationFallback formationBlocks
instance formationProgram_reals : NeZero formationProgram.realRegisters:=⟨by decide⟩
instance formationProgram_literals : NeZero formationProgram.literals:=⟨by decide⟩

end SchurFormal.InitialFormationVM
