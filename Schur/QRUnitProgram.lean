module

public import Schur.QRNormExecution
public import Schur.QRPhaseProgram
public import Schur.QRLeadingProgram
public import Schur.QRAxpyMemory
public import Schur.QRNormalizeMemory
public import Schur.FiniteBlockLinker
public import Schur.QRSubroutineCall

/-! A fixed linked Householder-vector program. Inputs native16..19 are
width, source buffer, destination buffer and leading index. Native23 is
the exceptional-return flag. The output occupies the destination buffer. -/

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational SchurFormal.QRNormVM SchurFormal.QRPhaseVM
open SchurFormal.QRLeadingVM SchurFormal.QRAxpyVM SchurFormal.QRNormalizeVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def unitShape : ProgramShape := ⟨32,29,250,2⟩
instance unitShape_reals : NeZero unitShape.realRegisters := ⟨by decide⟩
instance unitShape_literals : NeZero unitShape.literals := ⟨by decide⟩

@[expose] def unitConstants (i : Fin 2) : ℚ := if i.val=0 then 0 else 1

@[expose] def makeUnitBlock (P : Program) (start : ℕ)
    (hL : start+(P.extraLabels+1)≤251)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hret : P.code ret=.halt base) (next : Fin 251)
    (hR : P.realRegisters≤32) (hN : P.extraNaturals+3≤32) (hC : P.literals≤2) :
    FiniteBlock unitShape where
  source := P
  reals := labelOffset 0 (by change 0+P.realRegisters≤32;omega)
  naturals := labelOffset 0 (by change 0+(P.extraNaturals+3)≤32;omega)
  labels := labelOffset start hL
  literals := labelOffset 0 (by change 0+P.literals≤2;omega)
  returnLabel := ret
  returnBase := base
  returnCode := hret
  continuation := next

@[expose] def unitNormX : FiniteBlock unitShape :=
  makeUnitBlock normProgram 20 (by decide) 16 0 rfl 37 (by decide) (by decide) (by decide)

@[expose] def unitPhase : FiniteBlock unitShape :=
  makeUnitBlock phaseProgram 50 (by decide) 11 0 rfl 62 (by decide) (by decide) (by decide)

@[expose] def unitCopy : FiniteBlock unitShape :=
  makeUnitBlock axpyProgram 80 (by decide) 40 0 rfl 121 (by decide) (by decide) (by decide)

@[expose] def unitLeading : FiniteBlock unitShape :=
  makeUnitBlock leadingProgram 140 (by decide) 4 0 rfl 145 (by decide) (by decide) (by decide)

@[expose] def unitNormV : FiniteBlock unitShape :=
  makeUnitBlock normProgram 160 (by decide) 16 0 rfl 177 (by decide) (by decide) (by decide)

@[expose] def unitNormalize : FiniteBlock unitShape :=
  makeUnitBlock normalizeProgram 190 (by decide) 23 0 rfl 214 (by decide) (by decide) (by decide)

@[expose] def unitBlocks : List (FiniteBlock unitShape) :=
  [unitNormX,unitPhase,unitCopy,unitLeading,unitNormV,unitNormalize]

@[expose] def unitFallback (pc : Fin 251) : ShapeCode unitShape :=
  match pc.val with
  | 0 => .natural 20 0 1
  | 1 => .natural 21 1 2
  | 2 => .natural 22 2 3
  | 3 => .natural 23 0 4
  | 4 => .literal 21 0 5
  | 5 => .naturalArithmetic .add 3 16 20 6
  | 6 => .naturalArithmetic .add 4 17 20 20
  | 37 => .copy 16 6 38
  | 38 => .naturalArithmetic .mul 24 19 22 39
  | 39 => .naturalArithmetic .add 24 17 24 40
  | 40 => .load 17 24 41
  | 41 => .naturalArithmetic .add 24 24 21 42
  | 42 => .load 18 24 43
  | 43 => .equal 16 21 70 44
  | 44 => .copy 0 17 45
  | 45 => .copy 1 18 50
  | 62 => .copy 19 8 63
  | 63 => .copy 20 9 70
  | 70 => .copy 0 21 71
  | 71 => .copy 1 21 72
  | 72 => .naturalArithmetic .add 3 16 20 73
  | 73 => .naturalArithmetic .add 4 17 20 74
  | 74 => .naturalArithmetic .add 5 22 20 75
  | 75 => .naturalArithmetic .add 6 17 20 76
  | 76 => .naturalArithmetic .add 7 22 20 77
  | 77 => .naturalArithmetic .add 8 18 20 78
  | 78 => .naturalArithmetic .add 9 22 20 80
  | 121 => .equal 16 21 250 122
  | 122 => .copy 0 17 123
  | 123 => .copy 1 18 124
  | 124 => .copy 2 19 125
  | 125 => .copy 3 20 126
  | 126 => .copy 4 16 140
  | 145 => .naturalArithmetic .mul 24 19 22 146
  | 146 => .naturalArithmetic .add 24 18 24 147
  | 147 => .store 24 7 148
  | 148 => .naturalArithmetic .add 24 24 21 149
  | 149 => .store 24 8 150
  | 150 => .naturalArithmetic .add 3 16 20 151
  | 151 => .naturalArithmetic .add 4 18 20 160
  | 177 => .copy 2 6 178
  | 178 => .naturalArithmetic .add 3 16 20 179
  | 179 => .naturalArithmetic .add 4 18 20 180
  | 180 => .naturalArithmetic .add 5 18 20 190
  | 214 => .naturalArithmetic .add 23 9 20 250
  | _ => .halt 0

@[expose] def unitProgram : Program :=
  linkedProgram unitShape unitConstants unitFallback unitBlocks

instance unitProgram_reals : NeZero unitProgram.realRegisters := ⟨by decide⟩
instance unitProgram_literals : NeZero unitProgram.literals := ⟨by decide⟩

end SchurFormal.QRUnitVM
