module

public import Schur.QRReverseMemory
public import Schur.QRDotReversal
public import Schur.QRCoefficientProgram
public import Schur.QRVectorRefinement
public import Schur.CopyIntervals
public import Schur.QRSubroutineCall
public import Schur.QRStorageFrame

/-! Apply one stored rounded reflector to a strided matrix column.
Inputs native32..35 are width, w base, column base and workspace base.
Only m active entries of the two logical dot buffers are initialised. -/

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRReverseVM SchurFormal.QRDotVM
open SchurFormal.QRCoefficientVM SchurFormal.QRAxpyVM SchurFormal.CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def applyShape : ProgramShape := ⟨16,45,400,1⟩
instance applyShape_reals : NeZero applyShape.realRegisters := ⟨by decide⟩
instance applyShape_literals : NeZero applyShape.literals := ⟨by decide⟩

@[expose] def applyConstants (_ : Fin 1) : ℚ := 0

@[expose] def makeApplyBlock (P : Program) (start : ℕ)
    (hL : start+(P.extraLabels+1)≤401)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hret : P.code ret=.halt base) (next : Fin 401)
    (hR : P.realRegisters≤16) (hN : P.extraNaturals+3≤48) (hC : P.literals≤1) :
    FiniteBlock applyShape where
  source := P
  reals := labelOffset 0 (by change 0+P.realRegisters≤16;omega)
  naturals := labelOffset 0 (by change 0+(P.extraNaturals+3)≤48;omega)
  labels := labelOffset start hL
  literals := labelOffset 0 (by change 0+P.literals≤1;omega)
  returnLabel := ret
  returnBase := base
  returnCode := hret
  continuation := next

@[expose] def applyReverseW : FiniteBlock applyShape :=
  makeApplyBlock reverseProgram 20 (by decide) 25 0 rfl 46 (by decide) (by decide) (by decide)
@[expose] def applyReverseY : FiniteBlock applyShape :=
  makeApplyBlock reverseProgram 70 (by decide) 25 0 rfl 96 (by decide) (by decide) (by decide)
@[expose] def applyDot : FiniteBlock applyShape :=
  makeApplyBlock dotProgram 130 (by decide) 60 0 rfl 211 (by decide) (by decide) (by decide)
@[expose] def applyCoefficient : FiniteBlock applyShape :=
  makeApplyBlock coefficientProgram 220 (by decide) 2 0 rfl 223 (by decide) (by decide) (by decide)
@[expose] def applyAxpy : FiniteBlock applyShape :=
  makeApplyBlock axpyProgram 250 (by decide) 40 0 rfl 291 (by decide) (by decide) (by decide)
@[expose] def applyCopy : FiniteBlock applyShape :=
  makeApplyBlock copyProgram 320 (by decide) 40 6 rfl 361 (by decide) (by decide) (by decide)

@[expose] def applyBlocks : List (FiniteBlock applyShape) :=
  [applyReverseW,applyReverseY,applyDot,applyCoefficient,applyAxpy,applyCopy]

@[expose] def applyFallback (pc : Fin 401) : ShapeCode applyShape :=
  match pc.val with
  | 0 => .natural 40 0 1
  | 1 => .natural 41 1 2
  | 2 => .natural 42 2 3
  | 3 => .naturalArithmetic .mul 43 32 42 4
  | 4 => .naturalArithmetic .add 36 35 43 5
  | 5 => .naturalArithmetic .mul 44 43 32 6
  | 6 => .naturalArithmetic .add 37 36 44 7
  | 7 => .naturalArithmetic .add 38 37 43 8
  | 8 => .naturalArithmetic .add 3 32 40 9
  | 9 => .naturalArithmetic .add 4 33 40 10
  | 10 => .naturalArithmetic .add 5 42 40 11
  | 11 => .naturalArithmetic .add 6 35 40 12
  | 12 => .naturalArithmetic .add 7 42 40 13
  | 13 => .naturalArithmetic .add 8 41 40 20
  | 46 => .naturalArithmetic .add 3 32 40 47
  | 47 => .naturalArithmetic .add 4 34 40 48
  | 48 => .naturalArithmetic .add 5 43 40 49
  | 49 => .naturalArithmetic .add 6 36 40 50
  | 50 => .naturalArithmetic .add 7 43 40 51
  | 51 => .naturalArithmetic .add 8 40 40 70
  | 96 => .naturalArithmetic .add 0 32 40 97
  | 97 => .naturalArithmetic .add 3 35 40 98
  | 98 => .naturalArithmetic .add 4 36 40 130
  | 211 => .jump 220
  | 223 => .naturalArithmetic .add 3 32 40 224
  | 224 => .naturalArithmetic .add 4 33 40 225
  | 225 => .naturalArithmetic .add 5 42 40 226
  | 226 => .naturalArithmetic .add 6 34 40 227
  | 227 => .naturalArithmetic .add 7 43 40 228
  | 228 => .naturalArithmetic .add 8 37 40 229
  | 229 => .naturalArithmetic .add 9 42 40 250
  | 291 => .naturalArithmetic .add 3 32 40 292
  | 292 => .naturalArithmetic .add 4 41 40 293
  | 293 => .naturalArithmetic .add 5 37 40 294
  | 294 => .naturalArithmetic .add 6 34 40 295
  | 295 => .naturalArithmetic .add 7 41 40 296
  | 296 => .naturalArithmetic .add 8 32 40 297
  | 297 => .naturalArithmetic .add 9 40 40 298
  | 298 => .naturalArithmetic .add 10 40 40 299
  | 299 => .naturalArithmetic .add 11 40 40 300
  | 300 => .naturalArithmetic .add 12 40 40 320
  | 361 => .jump 400
  | _ => .halt 0

@[expose] def applyProgram : Program :=
  linkedProgram applyShape applyConstants applyFallback applyBlocks

instance applyProgram_reals : NeZero applyProgram.realRegisters := ⟨by decide⟩
instance applyProgram_literals : NeZero applyProgram.literals := ⟨by decide⟩

end SchurFormal.QRApplyVM
