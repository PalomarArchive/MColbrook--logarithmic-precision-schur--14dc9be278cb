module
public import Schur.QRUnitKernel
public import Schur.QRApplyKernel
public import Schur.QRTriangularMaskKernel
public import Schur.StridedFillProgram
public import Schur.CopyIntervals
public import Schur.QRZeroApply

public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.QRUnitVM SchurFormal.QRApplyVM
open SchurFormal.QRTriMaskVM SchurFormal.CopyVM SchurFormal.FillVM SchurFormal.StridedFillVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! A full left-accumulating Householder factorisation. Native48..52 hold
order, input matrix, R, left transform and workspace. The workspace starts
with two length-m complex vectors and then the reflector scratch buffers.
Native63 is the exceptional-return flag. The normal and exceptional return
share label1500. -/
@[expose] def factorShape : ProgramShape := ⟨32,61,1500,2⟩
instance factorShape_reals : NeZero factorShape.realRegisters := ⟨by decide⟩
instance factorShape_literals : NeZero factorShape.literals := ⟨by decide⟩

@[expose] def factorConstants (i : Fin 2) : ℚ := if i=0 then 0 else 1

@[expose] def makeFactorBlock (P : Program) (start : ℕ)
    (hL : start+(P.extraLabels+1)≤1501)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hret : P.code ret=.halt base) (next : Fin 1501)
    (hR : P.realRegisters≤32) (hN : P.extraNaturals+3≤64) (hC : P.literals≤2) :
    FiniteBlock factorShape where
  source := P
  reals := labelOffset 0 (by change 0+P.realRegisters≤32;omega)
  naturals := labelOffset 0 (by change 0+(P.extraNaturals+3)≤64;omega)
  labels := labelOffset start hL
  literals := labelOffset 0 (by change 0+P.literals≤2;omega)
  returnLabel := ret
  returnBase := base
  returnCode := hret
  continuation := next

@[expose] def factorInputCopy : FiniteBlock factorShape :=
  makeFactorBlock copyProgram 100 (by decide) 40 6 rfl 141 (by decide) (by decide) (by decide)
@[expose] def factorZeroIdentity : FiniteBlock factorShape :=
  makeFactorBlock fillProgram 150 (by decide) 10 4 rfl 161 (by decide) (by decide) (by decide)
@[expose] def factorIdentityDiagonal : FiniteBlock factorShape :=
  makeFactorBlock stridedFillProgram 170 (by decide) 10 4 rfl 181 (by decide) (by decide) (by decide)
@[expose] def factorColumnCopy : FiniteBlock factorShape :=
  makeFactorBlock copyProgram 220 (by decide) 40 6 rfl 261 (by decide) (by decide) (by decide)
@[expose] def factorTailZero : FiniteBlock factorShape :=
  makeFactorBlock fillProgram 280 (by decide) 10 4 rfl 291 (by decide) (by decide) (by decide)
@[expose] def factorUnit : FiniteBlock factorShape :=
  makeFactorBlock unitProgram 320 (by decide) 250 0 rfl 571 (by decide) (by decide) (by decide)
@[expose] def factorApply : FiniteBlock factorShape :=
  makeFactorBlock applyProgram 650 (by decide) 400 0 rfl 1051 (by decide) (by decide) (by decide)
@[expose] def factorMask : FiniteBlock factorShape :=
  makeFactorBlock triMaskProgram 1200 (by decide) 150 0 rfl 1351 (by decide) (by decide) (by decide)

@[expose] def factorBlocks : List (FiniteBlock factorShape) :=
  [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask]

@[expose] def factorFallback (pc : Fin 1501) : ShapeCode factorShape :=
  match pc.val with
  | 0 => .natural 60 0 1
  | 1 => .natural 61 1 2
  | 2 => .natural 62 2 3
  | 3 => .natural 63 0 4
  | 4 => .naturalArithmetic .add 56 52 60 5
  | 5 => .naturalArithmetic .mul 0 48 62 6
  | 6 => .naturalArithmetic .add 57 56 0 7
  | 7 => .naturalArithmetic .add 58 57 0 8
  | 8 => .naturalArithmetic .add 3 48 60 9
  | 9 => .naturalArithmetic .add 4 48 60 10
  | 10 => .naturalArithmetic .add 5 49 60 11
  | 11 => .naturalArithmetic .add 6 50 60 12
  | 12 => .naturalArithmetic .add 7 48 60 13
  | 13 => .naturalArithmetic .add 8 48 60 14
  | 14 => .naturalArithmetic .add 9 60 60 15
  | 15 => .naturalArithmetic .add 10 60 60 16
  | 16 => .naturalArithmetic .add 11 60 60 17
  | 17 => .naturalArithmetic .add 12 60 60 100
  | 141 => .naturalArithmetic .mul 0 48 48 142
  | 142 => .naturalArithmetic .mul 3 0 62 143
  | 143 => .naturalArithmetic .add 4 51 60 144
  | 144 => .literal 0 0 150
  | 161 => .naturalArithmetic .add 3 48 60 162
  | 162 => .naturalArithmetic .add 4 51 60 163
  | 163 => .naturalArithmetic .add 0 48 61 164
  | 164 => .naturalArithmetic .mul 5 0 62 165
  | 165 => .literal 0 1 170
  | 181 => .naturalArithmetic .add 53 60 60 190
  | 190 => .naturalLess 53 48 191 1500
  | 191 => .naturalArithmetic .add 3 48 60 192
  | 192 => .naturalArithmetic .add 4 61 60 193
  | 193 => .naturalArithmetic .add 5 50 60 194
  | 194 => .naturalArithmetic .add 6 56 60 195
  | 195 => .naturalArithmetic .add 7 48 60 196
  | 196 => .naturalArithmetic .add 8 61 60 197
  | 197 => .naturalArithmetic .add 9 60 60 198
  | 198 => .naturalArithmetic .add 10 53 60 199
  | 199 => .naturalArithmetic .add 11 60 60 200
  | 200 => .naturalArithmetic .add 12 60 60 220
  | 261 => .naturalArithmetic .mul 3 53 62 262
  | 262 => .naturalArithmetic .add 4 56 60 263
  | 263 => .literal 0 0 280
  | 291 => .naturalArithmetic .add 16 48 60 292
  | 292 => .naturalArithmetic .add 17 56 60 293
  | 293 => .naturalArithmetic .add 18 57 60 294
  | 294 => .naturalArithmetic .add 19 53 60 320
  | 571 => .naturalLess 23 61 572 1490
  | 572 => .naturalArithmetic .add 54 60 60 573
  | 573 => .naturalArithmetic .add 55 60 60 574
  | 574 => .naturalArithmetic .add 59 50 60 600
  | 600 => .naturalLess 54 48 601 1060
  | 601 => .naturalArithmetic .add 32 48 60 602
  | 602 => .naturalArithmetic .add 33 57 60 603
  | 603 => .naturalArithmetic .mul 0 54 62 604
  | 604 => .naturalArithmetic .add 34 59 0 605
  | 605 => .naturalArithmetic .add 35 58 60 650
  | 1051 => .naturalArithmetic .add 54 54 61 600
  | 1060 => .naturalLess 55 61 1061 1100
  | 1061 => .naturalArithmetic .add 55 61 60 1062
  | 1062 => .naturalArithmetic .add 54 60 60 1063
  | 1063 => .naturalArithmetic .add 59 51 60 600
  | 1100 => .naturalArithmetic .add 16 48 60 1101
  | 1101 => .naturalArithmetic .add 17 50 60 1102
  | 1102 => .naturalArithmetic .add 18 58 60 1103
  | 1103 => .naturalArithmetic .add 19 53 61 1200
  | 1351 => .naturalArithmetic .add 53 53 61 190
  | 1490 => .natural 63 1 1500
  | _ => .halt 0

@[expose] def factorProgram : Program :=
  linkedProgram factorShape factorConstants factorFallback factorBlocks
instance factorProgram_reals : NeZero factorProgram.realRegisters := ⟨by decide⟩
instance factorProgram_literals : NeZero factorProgram.literals := ⟨by decide⟩

end SchurFormal.QRFactorVM
