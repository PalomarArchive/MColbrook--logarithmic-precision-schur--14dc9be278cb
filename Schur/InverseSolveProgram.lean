module
public import Schur.InverseKernelDivProgram
public import Schur.FiniteBlockExecution
public import Schur.QRSubroutineCall
public import Schur.QRStorageFrame
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.InverseDivVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Back substitution uses descending rows and an ascending sequence of
rounded product/subtraction pairs. R and the left QR transform U are
read-only. The inverse is stored in a separate buffer X.
Native32..35 hold order, R base, U base and X base. Native47 is the
exception flag, and label300 is the active return. -/
@[expose] def solveShape : ProgramShape := ⟨32,45,300,1⟩
instance solveShape_reals : NeZero solveShape.realRegisters := ⟨by decide⟩
instance solveShape_literals : NeZero solveShape.literals := ⟨by decide⟩
@[expose] def solveConstants (_ : Fin 1) : ℚ := 0

@[expose] def solveDivision : FiniteBlock solveShape where
  source := complexDivProgram
  reals := labelOffset 0 (by decide)
  naturals := labelOffset 0 (by decide)
  labels := labelOffset 200 (by decide)
  literals := labelOffset 0 (by decide)
  returnLabel := 21
  returnBase := 0
  returnCode := rfl
  continuation := 222

@[expose] def solveBlocks : List (FiniteBlock solveShape) := [solveDivision]

@[expose] def solveFallback (pc : Fin 301) : ShapeCode solveShape :=
  match pc.val with
  | 0 => .natural 40 0 1
  | 1 => .natural 41 1 2
  | 2 => .natural 42 2 3
  | 3 => .natural 47 0 4
  | 4 => .naturalArithmetic .add 36 40 40 5
  | 5 => .naturalLess 36 32 6 300
  | 6 => .naturalArithmetic .add 37 32 40 7
  | 7 => .naturalLess 40 37 8 260
  | 8 => .naturalArithmetic .sub 38 37 41 9
  | 9 => .naturalArithmetic .add 39 38 41 10
  | 10 => .naturalArithmetic .mul 46 38 32 11
  | 11 => .naturalArithmetic .add 46 46 36 12
  | 12 => .naturalArithmetic .mul 46 46 42 13
  | 13 => .naturalArithmetic .add 43 34 46 14
  | 14 => .load 16 43 15
  | 15 => .naturalArithmetic .add 43 43 41 16
  | 16 => .load 17 43 30
  | 30 => .naturalLess 39 32 31 100
  | 31 => .naturalArithmetic .mul 46 32 38 32
  | 32 => .naturalArithmetic .add 46 46 39 33
  | 33 => .naturalArithmetic .mul 46 46 42 34
  | 34 => .naturalArithmetic .add 43 33 46 35
  | 35 => .load 0 43 36
  | 36 => .naturalArithmetic .add 43 43 41 37
  | 37 => .load 1 43 38
  | 38 => .naturalArithmetic .mul 46 32 39 39
  | 39 => .naturalArithmetic .add 46 46 36 40
  | 40 => .naturalArithmetic .mul 46 46 42 41
  | 41 => .naturalArithmetic .add 44 35 46 42
  | 42 => .load 2 44 43
  | 43 => .naturalArithmetic .add 44 44 41 44
  | 44 => .load 3 44 45
  | 45 => .arithmetic .mul 4 0 2 46
  | 46 => .arithmetic .mul 5 1 3 47
  | 47 => .arithmetic .mul 6 0 3 48
  | 48 => .arithmetic .mul 7 1 2 49
  | 49 => .arithmetic .sub 8 4 5 50
  | 50 => .arithmetic .add 9 6 7 51
  | 51 => .arithmetic .sub 16 16 8 52
  | 52 => .arithmetic .sub 17 17 9 53
  | 53 => .naturalArithmetic .add 39 39 41 30
  | 100 => .copy 0 16 101
  | 101 => .copy 1 17 102
  | 102 => .naturalArithmetic .mul 46 32 38 103
  | 103 => .naturalArithmetic .add 46 46 38 104
  | 104 => .naturalArithmetic .mul 46 46 42 105
  | 105 => .naturalArithmetic .add 43 33 46 106
  | 106 => .load 2 43 107
  | 107 => .naturalArithmetic .add 43 43 41 108
  | 108 => .load 3 43 200
  | 222 => .naturalLess 3 41 223 290
  | 223 => .naturalArithmetic .mul 46 32 38 224
  | 224 => .naturalArithmetic .add 46 46 36 225
  | 225 => .naturalArithmetic .mul 46 46 42 226
  | 226 => .naturalArithmetic .add 45 35 46 227
  | 227 => .store 45 13 228
  | 228 => .naturalArithmetic .add 45 45 41 229
  | 229 => .store 45 14 230
  | 230 => .naturalArithmetic .add 37 38 40 7
  | 260 => .naturalArithmetic .add 36 36 41 5
  | 290 => .natural 47 1 300
  | _ => .halt 0

@[expose] def solveProgram : Program :=
  linkedProgram solveShape solveConstants solveFallback solveBlocks
instance solveProgram_reals : NeZero solveProgram.realRegisters := ⟨by decide⟩
instance solveProgram_literals : NeZero solveProgram.literals := ⟨by decide⟩

@[expose] def solveDivisionEmbedding (fallback : Fin 301 → ShapeCode solveShape) :
    SubroutineEmbedding complexDivProgram (linkedProgram solveShape solveConstants fallback solveBlocks) := by
  exact @finiteBlockEmbedding solveShape solveConstants fallback [] [] solveDivision
    (by intro i;fin_cases i <;> rfl)
    (by intro a ha;simp at ha)

@[expose] def SolveControl (pc : Fin 301) : Prop := pc.val<200 ∨ 222≤pc.val

theorem solve_control_code (pc : Fin 301) (h : SolveControl pc) :
    solveProgram.code pc=solveFallback pc := by
  have hn : blockCodeAt solveDivision pc=none := by
    apply blockCodeAt_none
    intro i
    apply Fin.ne_of_val_ne
    change 200+i.val≠pc.val
    have hi := i.isLt
    change i.val<22 at hi
    unfold SolveControl at h
    omega
  change linkedCode solveFallback [solveDivision] pc=_
  simp only [linkedCode,hn,Option.getD_none]

theorem solve_division_return_code : solveProgram.code 221=.jump 222 := by
  exact linkedCode_return solveFallback [] [] solveDivision (by intro a ha;simp at ha)

end SchurFormal.InverseSolveVM
