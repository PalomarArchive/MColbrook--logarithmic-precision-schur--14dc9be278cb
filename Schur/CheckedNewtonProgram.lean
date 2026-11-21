module
public import Schur.InverseQRControl
public import Schur.ComponentArithmeticProgram
public import Schur.MatrixMagnitudeProgram
public import Schur.FiniteBlockLinker
public import Schur.NativeExpressionCompilerLink
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] def newtonShape : ProgramShape := ⟨64,125,2499,3⟩
instance : NeZero newtonShape.realRegisters := ⟨by decide⟩
instance : NeZero newtonShape.literals := ⟨by decide⟩
@[expose] def newtonConstants (i : Fin 3) : ℚ := if i=0 then 0 else if i=1 then 1 else 1/2

@[expose] def makeBlock (P : Program) (start : ℕ)
    (hL : start+(P.extraLabels+1) ≤ 2500)
    (ret : Fin (P.extraLabels+1)) (out : Fin (P.extraNaturals+3))
    (hret : P.code ret=.halt out) (next : Fin 2500)
    (hR : P.realRegisters ≤ 64) (hN : P.extraNaturals+3 ≤ 128) (hK : P.literals ≤ 3) :
    FiniteBlock newtonShape where
  source := P
  reals := labelOffset 0 (by change 0+P.realRegisters ≤ 64;omega)
  naturals := labelOffset 0 (by change 0+(P.extraNaturals+3) ≤ 128;omega)
  labels := labelOffset start hL
  literals := labelOffset 0 (by change 0+P.literals ≤ 3;omega)
  returnLabel := ret
  returnBase := out
  returnCode := hret
  continuation := next


@[expose] def initialScan : FiniteBlock newtonShape :=
  makeBlock MagnitudeScanVM.scanProgram 100 (by decide) 12 0 rfl 13 (by decide) (by decide) (by decide)

@[expose] def scanU : FiniteBlock newtonShape :=
  makeBlock MagnitudeScanVM.scanProgram 120 (by decide) 12 0 rfl 28 (by decide) (by decide) (by decide)

@[expose] def scanR : FiniteBlock newtonShape :=
  makeBlock MagnitudeScanVM.scanProgram 140 (by decide) 12 0 rfl 34 (by decide) (by decide) (by decide)

@[expose] def scanX : FiniteBlock newtonShape :=
  makeBlock MagnitudeScanVM.scanProgram 160 (by decide) 12 0 rfl 40 (by decide) (by decide) (by decide)

@[expose] def scanY : FiniteBlock newtonShape :=
  makeBlock MagnitudeScanVM.scanProgram 180 (by decide) 12 0 rfl 57 (by decide) (by decide) (by decide)

@[expose] def inverseBlock : FiniteBlock newtonShape :=
  makeBlock InverseQRVM.inverseProgram 200 (by decide) 2100 0 InverseQRVM.inverse_code_2100 22 (by decide) (by decide) (by decide)

@[expose] def addBlock : FiniteBlock newtonShape :=
  makeBlock (ComponentArithmeticVM.componentProgram .add true) 2400 (by decide) 18 0 rfl 46 (by decide) (by decide) (by decide)

@[expose] def halfBlock : FiniteBlock newtonShape :=
  makeBlock (ComponentArithmeticVM.componentProgram .mul false) 2430 (by decide) 18 0 rfl 52 (by decide) (by decide) (by decide)

@[expose] def newtonBlocks : List (FiniteBlock newtonShape) :=
  [initialScan,scanU,scanR,scanX,scanY,inverseBlock,addBlock,halfBlock]

@[expose] def newtonFallback (pc : Fin 2500) : ShapeCode newtonShape :=
  match pc.val with
  | 0 => .natural 104 0 1
  | 1 => .natural 105 1 2
  | 2 => .natural 106 2 3
  | 3 => .natural 103 0 4
  | 4 => .natural 108 0 5
  | 5 => .naturalArithmetic .mul 107 96 96 6
  | 6 => .naturalArithmetic .mul 107 107 106 7
  | 7 => .literal 34 2 8
  | 8 => .naturalArithmetic .add 3 107 104 9
  | 9 => .naturalArithmetic .add 4 97 104 10
  | 10 => .copy 0 32 11
  | 11 => .copy 1 33 12
  | 12 => .jump 100
  | 13 => .naturalEqual 9 104 14 90
  | 14 => .naturalLess 103 102 15 2499
  | 15 => .naturalArithmetic .add 64 96 104 16
  | 16 => .naturalArithmetic .add 65 97 104 17
  | 17 => .naturalArithmetic .add 66 98 104 18
  | 18 => .naturalArithmetic .add 67 99 104 19
  | 19 => .naturalArithmetic .add 68 100 104 20
  | 20 => .naturalArithmetic .add 69 101 104 21
  | 21 => .jump 200
  | 22 => .naturalEqual 79 104 23 90
  | 23 => .naturalArithmetic .add 3 107 104 24
  | 24 => .naturalArithmetic .add 4 99 104 25
  | 25 => .copy 0 32 26
  | 26 => .copy 1 33 27
  | 27 => .jump 120
  | 28 => .naturalEqual 9 104 29 90
  | 29 => .naturalArithmetic .add 3 107 104 30
  | 30 => .naturalArithmetic .add 4 98 104 31
  | 31 => .copy 0 32 32
  | 32 => .copy 1 33 33
  | 33 => .jump 140
  | 34 => .naturalEqual 9 104 35 90
  | 35 => .naturalArithmetic .add 3 107 104 36
  | 36 => .naturalArithmetic .add 4 100 104 37
  | 37 => .copy 0 32 38
  | 38 => .copy 1 33 39
  | 39 => .jump 160
  | 40 => .naturalEqual 9 104 41 90
  | 41 => .naturalArithmetic .add 3 107 104 42
  | 42 => .naturalArithmetic .add 4 97 104 43
  | 43 => .naturalArithmetic .add 5 100 104 44
  | 44 => .naturalArithmetic .add 6 97 104 45
  | 45 => .jump 2400
  | 46 => .naturalArithmetic .add 3 107 104 47
  | 47 => .naturalArithmetic .add 4 97 104 48
  | 48 => .naturalArithmetic .add 5 104 104 49
  | 49 => .naturalArithmetic .add 6 97 104 50
  | 50 => .copy 1 34 51
  | 51 => .jump 2430
  | 52 => .naturalArithmetic .add 3 107 104 53
  | 53 => .naturalArithmetic .add 4 97 104 54
  | 54 => .copy 0 32 55
  | 55 => .copy 1 33 56
  | 56 => .jump 180
  | 57 => .naturalEqual 9 104 58 90
  | 58 => .naturalArithmetic .add 103 103 105 14
  | 90 => .natural 108 1 2499
  | _ => .halt 0

@[expose] def newtonProgram : Program :=
  linkedProgram newtonShape newtonConstants newtonFallback newtonBlocks

instance : NeZero newtonProgram.realRegisters := ⟨by decide⟩

@[expose] def initialScanEmbedding : SubroutineEmbedding MagnitudeScanVM.scanProgram newtonProgram :=
  finiteBlockEmbedding (s:=newtonShape) newtonConstants newtonFallback [] [scanU,scanR,scanX,scanY,inverseBlock,addBlock,halfBlock]
    initialScan (by intro i;fin_cases i <;> rfl) (by
      intro c hc;simp at hc)

@[expose] def scanUEmbedding : SubroutineEmbedding MagnitudeScanVM.scanProgram newtonProgram :=
  finiteBlockEmbedding (s:=newtonShape) newtonConstants newtonFallback [initialScan] [scanR,scanX,scanY,inverseBlock,addBlock,halfBlock]
    scanU (by intro i;fin_cases i <;> rfl) (by
      intro c hc i j heq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl
      · have hv := congrArg Fin.val heq
        change 100+i.val=120+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega)

@[expose] def scanREmbedding : SubroutineEmbedding MagnitudeScanVM.scanProgram newtonProgram :=
  finiteBlockEmbedding (s:=newtonShape) newtonConstants newtonFallback [initialScan,scanU] [scanX,scanY,inverseBlock,addBlock,halfBlock]
    scanR (by intro i;fin_cases i <;> rfl) (by
      intro c hc i j heq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · have hv := congrArg Fin.val heq
        change 100+i.val=140+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 120+i.val=140+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega)

@[expose] def scanXEmbedding : SubroutineEmbedding MagnitudeScanVM.scanProgram newtonProgram :=
  finiteBlockEmbedding (s:=newtonShape) newtonConstants newtonFallback [initialScan,scanU,scanR] [scanY,inverseBlock,addBlock,halfBlock]
    scanX (by intro i;fin_cases i <;> rfl) (by
      intro c hc i j heq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl
      · have hv := congrArg Fin.val heq
        change 100+i.val=160+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 120+i.val=160+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 140+i.val=160+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega)

@[expose] def scanYEmbedding : SubroutineEmbedding MagnitudeScanVM.scanProgram newtonProgram :=
  finiteBlockEmbedding (s:=newtonShape) newtonConstants newtonFallback [initialScan,scanU,scanR,scanX] [inverseBlock,addBlock,halfBlock]
    scanY (by intro i;fin_cases i <;> rfl) (by
      intro c hc i j heq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · have hv := congrArg Fin.val heq
        change 100+i.val=180+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 120+i.val=180+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 140+i.val=180+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 160+i.val=180+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega)

@[expose] def inverseBlockEmbedding : SubroutineEmbedding InverseQRVM.inverseProgram newtonProgram :=
  finiteBlockEmbedding (s:=newtonShape) newtonConstants newtonFallback [initialScan,scanU,scanR,scanX,scanY] [addBlock,halfBlock]
    inverseBlock (by intro i;fin_cases i <;> rfl) (by
      intro c hc i j heq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · have hv := congrArg Fin.val heq
        change 100+i.val=200+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 120+i.val=200+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 140+i.val=200+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 160+i.val=200+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 180+i.val=200+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega)

@[expose] def addBlockEmbedding : SubroutineEmbedding (ComponentArithmeticVM.componentProgram .add true) newtonProgram :=
  finiteBlockEmbedding (s:=newtonShape) newtonConstants newtonFallback [initialScan,scanU,scanR,scanX,scanY,inverseBlock] [halfBlock]
    addBlock (by intro i;fin_cases i <;> rfl) (by
      intro c hc i j heq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · have hv := congrArg Fin.val heq
        change 100+i.val=2400+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 120+i.val=2400+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 140+i.val=2400+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 160+i.val=2400+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 180+i.val=2400+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 200+i.val=2400+j.val at hv
        have hi : i.val < 2101 := i.isLt
        omega)

@[expose] def halfBlockEmbedding : SubroutineEmbedding (ComponentArithmeticVM.componentProgram .mul false) newtonProgram :=
  finiteBlockEmbedding (s:=newtonShape) newtonConstants newtonFallback [initialScan,scanU,scanR,scanX,scanY,inverseBlock,addBlock] []
    halfBlock (by intro i;fin_cases i <;> rfl) (by
      intro c hc i j heq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hv := congrArg Fin.val heq
        change 100+i.val=2430+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 120+i.val=2430+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 140+i.val=2430+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 160+i.val=2430+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 180+i.val=2430+j.val at hv
        have hi : i.val < 13 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 200+i.val=2430+j.val at hv
        have hi : i.val < 2101 := i.isLt
        omega
      · have hv := congrArg Fin.val heq
        change 2400+i.val=2430+j.val at hv
        have hi : i.val < 19 := i.isLt
        omega)

theorem newton_program_control (pc : Fin 2500) (hpc : pc.val < 100 ∨ 2449 ≤ pc.val) :
    newtonProgram.code pc=newtonFallback pc := by
  apply SchurFormal.NativeControl.Compiler.linkedCode_fallback (shape:=newtonShape)
  intro b hb j heq
  simp only [newtonBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := congrArg Fin.val heq
    change 100+j.val=pc.val at hv
    have hj : j.val < 13 := j.isLt
    omega
  · have hv := congrArg Fin.val heq
    change 120+j.val=pc.val at hv
    have hj : j.val < 13 := j.isLt
    omega
  · have hv := congrArg Fin.val heq
    change 140+j.val=pc.val at hv
    have hj : j.val < 13 := j.isLt
    omega
  · have hv := congrArg Fin.val heq
    change 160+j.val=pc.val at hv
    have hj : j.val < 13 := j.isLt
    omega
  · have hv := congrArg Fin.val heq
    change 180+j.val=pc.val at hv
    have hj : j.val < 13 := j.isLt
    omega
  · have hv := congrArg Fin.val heq
    change 200+j.val=pc.val at hv
    have hj : j.val < 2101 := j.isLt
    omega
  · have hv := congrArg Fin.val heq
    change 2400+j.val=pc.val at hv
    have hj : j.val < 19 := j.isLt
    omega
  · have hv := congrArg Fin.val heq
    change 2430+j.val=pc.val at hv
    have hj : j.val < 19 := j.isLt
    omega

theorem newton_program_return : newtonProgram.code 2499=.halt 0 := by
  rw [newton_program_control 2499 (by decide)]
  rfl

#print axioms newton_program_control
#print axioms newton_program_return
end SchurFormal.CheckedNewtonVM
