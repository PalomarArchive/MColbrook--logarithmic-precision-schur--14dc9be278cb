module

public import Schur.FillProgram
public import Schur.QRTriangularMaskValue
public import Schur.QRSubroutineCall
public import Schur.QRStorageFrame

public section
namespace SchurFormal.QRTriMaskVM
open SchurFormal.Operational SchurFormal.FillVM SchurFormal.MaskVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def triMaskShape : ProgramShape := ⟨8,29,150,2⟩
instance triMaskShape_reals : NeZero triMaskShape.realRegisters := ⟨by decide⟩
instance triMaskShape_literals : NeZero triMaskShape.literals := ⟨by decide⟩

@[expose] def triMaskConstants (i : Fin 2) : ℚ := if i=0 then 0 else 1

@[expose] def makeTriMaskBlock (P : Program) (start : ℕ)
    (hL : start+(P.extraLabels+1)≤151)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hret : P.code ret=.halt base) (next : Fin 151)
    (hR : P.realRegisters≤8) (hN : P.extraNaturals+3≤32) (hC : P.literals≤2) :
    FiniteBlock triMaskShape where
  source := P
  reals := labelOffset 0 (by change 0+P.realRegisters≤8;omega)
  naturals := labelOffset 0 (by change 0+(P.extraNaturals+3)≤32;omega)
  labels := labelOffset start hL
  literals := labelOffset 0 (by change 0+P.literals≤2;omega)
  returnLabel := ret
  returnBase := base
  returnCode := hret
  continuation := next

@[expose] def triMaskZero : FiniteBlock triMaskShape :=
  makeTriMaskBlock fillProgram 20 (by decide) 10 4 rfl 31 (by decide) (by decide) (by decide)
@[expose] def triMaskOne : FiniteBlock triMaskShape :=
  makeTriMaskBlock fillProgram 50 (by decide) 10 4 rfl 61 (by decide) (by decide) (by decide)
@[expose] def triMaskCore : FiniteBlock triMaskShape :=
  makeTriMaskBlock maskProgram 80 (by decide) 50 3 rfl 131 (by decide) (by decide) (by decide)

@[expose] def triMaskBlocks : List (FiniteBlock triMaskShape) :=
  [triMaskZero,triMaskOne,triMaskCore]

@[expose] def triMaskFallback (pc : Fin 151) : ShapeCode triMaskShape :=
  match pc.val with
  | 0 => .natural 20 0 1
  | 1 => .natural 21 1 2
  | 2 => .naturalArithmetic .add 22 16 21 3
  | 3 => .naturalArithmetic .add 23 19 21 4
  | 4 => .literal 0 0 5
  | 5 => .naturalArithmetic .add 3 22 20 6
  | 6 => .naturalArithmetic .add 4 18 20 20
  | 31 => .literal 0 1 32
  | 32 => .naturalArithmetic .add 3 23 20 33
  | 33 => .naturalArithmetic .add 4 18 20 50
  | 61 => .naturalArithmetic .add 0 16 20 62
  | 62 => .naturalArithmetic .add 3 17 20 63
  | 63 => .naturalArithmetic .add 4 18 20 80
  | 131 => .jump 150
  | _ => .halt 0

@[expose] def triMaskProgram : Program :=
  linkedProgram triMaskShape triMaskConstants triMaskFallback triMaskBlocks

instance triMaskProgram_reals : NeZero triMaskProgram.realRegisters := ⟨by decide⟩
instance triMaskProgram_literals : NeZero triMaskProgram.literals := ⟨by decide⟩

end SchurFormal.QRTriMaskVM
