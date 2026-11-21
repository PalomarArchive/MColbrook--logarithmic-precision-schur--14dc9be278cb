module
public import Schur.CheckedNewtonProgram
public import Schur.InitialShiftProgram
public import Schur.TraceRankLayout
public import Schur.SamplerMatrixLayout
public import Schur.QRFactorProgram
public import Schur.AdjointProgram
public import Schur.FillProgram
public import Schur.StridedFillProgram
public import Schur.CopyProgram
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

@[expose] def splitShape : ProgramShape := ⟨192,189,5999,8⟩
instance : NeZero splitShape.realRegisters := ⟨by decide⟩
instance : NeZero splitShape.literals := ⟨by decide⟩
@[expose] def splitConstants (i : Fin 8) : ℚ := match i.val with
  | 0=>0 | 1=>1 | 2=>2 | 3=>4 | 4=>16 | 5=>1/2 | 6=> -(1/2) | _=>3

@[expose] def newtonLiterals : Fin 3 ↪ Fin 8 where
  toFun i := if i=0 then 0 else if i=1 then 1 else 5
  inj' := by intro i j h;fin_cases i <;> fin_cases j <;> simp_all
@[expose] def rankLiterals : Fin 5 ↪ Fin 8 where
  toFun i := match i.val with | 0=>5 | 1=>6 | 2=>1 | 3=>7 | _=>0
  inj' := by intro i j h;fin_cases i <;> fin_cases j <;> simp_all

@[expose] def splitBlock (P : Program) (start : ℕ)
    (hL : start+(P.extraLabels+1)≤6000)
    (ret : Fin (P.extraLabels+1)) (out : Fin (P.extraNaturals+3))
    (hret : P.code ret=.halt out) (next : Fin 6000)
    (hR : P.realRegisters≤192) (hN : P.extraNaturals+3≤192)
    (literalMap : Fin P.literals ↪ Fin 8) : FiniteBlock splitShape where
  source:=P
  reals:=labelOffset 0 (by change 0+P.realRegisters≤192;omega)
  naturals:=labelOffset 0 (by change 0+(P.extraNaturals+3)≤192;omega)
  labels:=labelOffset start hL
  literals:=literalMap
  returnLabel:=ret
  returnBase:=out
  returnCode:=hret
  continuation:=next

@[expose] def shiftBlock : FiniteBlock splitShape :=
  splitBlock (InitialShiftVM.shiftProgram) 300 (by decide) 34 0 (rfl) 50 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def newtonBlock : FiniteBlock splitShape :=
  splitBlock (CheckedNewtonVM.newtonProgram) 400 (by decide) 2499 0 (CheckedNewtonVM.newton_program_return) 65 (by decide) (by decide) newtonLiterals

@[expose] def fillIBlock : FiniteBlock splitShape :=
  splitBlock (FillVM.fillProgram) 3000 (by decide) 10 4 (rfl) 70 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def diagonalIBlock : FiniteBlock splitShape :=
  splitBlock (StridedFillVM.stridedFillProgram) 3020 (by decide) 10 4 (rfl) 80 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def subtractBlock : FiniteBlock splitShape :=
  splitBlock (ComponentArithmeticVM.componentProgram .sub true) 3040 (by decide) 18 0 (rfl) 90 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def halfBlock : FiniteBlock splitShape :=
  splitBlock (ComponentArithmeticVM.componentProgram .mul false) 3060 (by decide) 18 0 (rfl) 100 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def scanPBlock : FiniteBlock splitShape :=
  splitBlock (MagnitudeScanVM.scanProgram) 3080 (by decide) 12 0 (rfl) 110 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def rankBlock : FiniteBlock splitShape :=
  splitBlock (TraceRankControllerVM.rankProgram) 3100 (by decide) 74 0 (TraceRankControllerVM.rank_program_return) 120 (by decide) (by decide) rankLiterals

@[expose] def samplerBlock : FiniteBlock splitShape :=
  splitBlock (SamplerMatrixVM.matrixProgram) 3200 (by decide) 449 0 (SamplerMatrixVM.matrix_program_return) 150 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def fillOBlock : FiniteBlock splitShape :=
  splitBlock (FillVM.fillProgram) 3700 (by decide) 10 4 (rfl) 160 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def copyOBlock : FiniteBlock splitShape :=
  splitBlock (CopyVM.copyProgram) 3720 (by decide) 40 6 (rfl) 180 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def scanOBlock : FiniteBlock splitShape :=
  splitBlock (MagnitudeScanVM.scanProgram) 3770 (by decide) 12 0 (rfl) 190 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def multiplyBlock : FiniteBlock splitShape :=
  splitBlock (MultiplyVM.multiplyProgram) 3800 (by decide) 80 5 (rfl) 200 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def scanABlock : FiniteBlock splitShape :=
  splitBlock (MagnitudeScanVM.scanProgram) 3900 (by decide) 12 0 (rfl) 210 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def factorBlock : FiniteBlock splitShape :=
  splitBlock (QRFactorVM.factorProgram) 4000 (by decide) 1500 0 (QRFactorVM.factor_code_1500) 220 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def scanUBlock : FiniteBlock splitShape :=
  splitBlock (MagnitudeScanVM.scanProgram) 5510 (by decide) 12 0 (rfl) 230 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def scanRBlock : FiniteBlock splitShape :=
  splitBlock (MagnitudeScanVM.scanProgram) 5530 (by decide) 12 0 (rfl) 240 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def adjointBlock : FiniteBlock splitShape :=
  splitBlock (AdjointVM.adjointProgram) 5600 (by decide) 40 5 (rfl) 5999 (by decide) (by decide) (labelOffset 0 (by decide))

@[expose] def splitBlocks : List (FiniteBlock splitShape) :=
  [shiftBlock, newtonBlock, fillIBlock, diagonalIBlock, subtractBlock, halfBlock, scanPBlock, rankBlock, samplerBlock, fillOBlock, copyOBlock, scanOBlock, multiplyBlock, scanABlock, factorBlock, scanUBlock, scanRBlock, adjointBlock]

@[expose] def splitFallback (pc : Fin 6000) : ShapeCode splitShape :=
  match pc.val with
  | 0=>.natural 157 0 1
  | 1=>.natural 158 1 2
  | 2=>.natural 159 2 3
  | 3=>.natural 133 0 4
  | 4=>.natural 134 0 5
  | 5=>.naturalArithmetic .mul 145 128 128 6
  | 6=>.naturalArithmetic .mul 145 145 159 7
  | 7=>.naturalArithmetic .add 144 131 157 8
  | 8=>.naturalArithmetic .add 146 144 145 9
  | 9=>.naturalArithmetic .add 147 146 145 10
  | 10=>.naturalArithmetic .add 148 147 145 11
  | 11=>.natural 161 4 12
  | 12=>.naturalArithmetic .mul 165 128 161 13
  | 13=>.naturalArithmetic .add 149 148 145 14
  | 14=>.naturalArithmetic .add 149 149 165 15
  | 15=>.naturalArithmetic .add 151 146 157 16
  | 16=>.naturalArithmetic .add 152 147 157 17
  | 17=>.naturalArithmetic .add 153 148 157 18
  | 18=>.naturalArithmetic .add 154 148 145 19
  | 19=>.naturalArithmetic .add 155 154 145 20
  | 20=>.naturalArithmetic .add 155 155 165 21
  | 21=>.natural 162 10 22
  | 22=>.naturalArithmetic .mul 156 145 162 23
  | 23=>.naturalArithmetic .add 156 156 131 24
  | 24=>.natural 163 16 25
  | 25=>.naturalArithmetic .mul 165 128 163 26
  | 26=>.naturalArithmetic .add 156 156 165 27
  | 27=>.natural 164 20 28
  | 28=>.naturalArithmetic .mul 150 145 164 29
  | 29=>.naturalArithmetic .add 150 150 131 30
  | 30=>.naturalArithmetic .add 3 128 157 31
  | 31=>.naturalArithmetic .add 4 143 157 32
  | 32=>.naturalArithmetic .add 5 129 157 33
  | 33=>.naturalArithmetic .add 6 144 157 34
  | 34=>.copy 0 128 300
  | 50=>.naturalArithmetic .add 96 128 157 51
  | 51=>.naturalArithmetic .add 97 144 157 52
  | 52=>.naturalArithmetic .add 98 146 157 53
  | 53=>.naturalArithmetic .add 99 147 157 54
  | 54=>.naturalArithmetic .add 100 148 157 55
  | 55=>.naturalArithmetic .add 101 149 157 56
  | 56=>.naturalArithmetic .add 102 137 157 57
  | 57=>.literal 0 0 58
  | 58=>.arithmetic .sub 160 0 129 59
  | 59=>.copy 32 160 60
  | 60=>.copy 33 129 400
  | 65=>.naturalEqual 108 157 66 290
  | 66=>.naturalArithmetic .add 3 145 157 67
  | 67=>.naturalArithmetic .add 4 146 157 68
  | 68=>.literal 0 0 3000
  | 70=>.naturalArithmetic .add 3 128 157 71
  | 71=>.naturalArithmetic .add 4 146 157 72
  | 72=>.naturalArithmetic .add 5 128 158 73
  | 73=>.naturalArithmetic .mul 5 5 159 74
  | 74=>.literal 0 1 3020
  | 80=>.naturalArithmetic .add 3 145 157 81
  | 81=>.naturalArithmetic .add 4 146 157 82
  | 82=>.naturalArithmetic .add 5 144 157 83
  | 83=>.naturalArithmetic .add 6 144 157 84
  | 84=>.jump 3040
  | 90=>.naturalArithmetic .add 3 145 157 91
  | 91=>.naturalArithmetic .add 4 144 157 92
  | 92=>.naturalArithmetic .add 5 157 157 93
  | 93=>.naturalArithmetic .add 6 144 157 94
  | 94=>.literal 1 5 3060
  | 100=>.naturalArithmetic .add 3 145 157 101
  | 101=>.naturalArithmetic .add 4 144 157 102
  | 102=>.copy 0 160 103
  | 103=>.copy 1 129 3080
  | 110=>.naturalEqual 9 157 111 290
  | 111=>.naturalArithmetic .add 3 128 157 112
  | 112=>.naturalArithmetic .add 4 144 157 3100
  | 120=>.naturalEqual 8 157 121 290
  | 121=>.naturalArithmetic .add 132 9 157 122
  | 122=>.naturalEqual 132 157 260 123
  | 123=>.naturalEqual 132 128 260 130
  | 130=>.naturalArithmetic .mul 160 128 132 131
  | 131=>.naturalArithmetic .add 3 138 157 132
  | 132=>.naturalArithmetic .add 4 139 157 133
  | 133=>.naturalArithmetic .add 5 140 157 134
  | 134=>.naturalArithmetic .add 6 160 157 135
  | 135=>.naturalArithmetic .add 7 150 157 136
  | 136=>.naturalArithmetic .add 8 135 157 137
  | 137=>.naturalArithmetic .add 9 136 157 138
  | 138=>.naturalArithmetic .add 18 128 157 139
  | 139=>.naturalArithmetic .add 19 132 157 140
  | 140=>.copy 13 130 141
  | 141=>.copy 22 131 3200
  | 150=>.naturalEqual 15 157 151 290
  | 151=>.naturalArithmetic .add 135 8 157 152
  | 152=>.naturalArithmetic .add 3 145 157 153
  | 153=>.naturalArithmetic .add 4 151 157 154
  | 154=>.literal 0 0 3700
  | 160=>.naturalArithmetic .add 3 128 157 161
  | 161=>.naturalArithmetic .add 4 132 157 162
  | 162=>.naturalArithmetic .add 5 150 157 163
  | 163=>.naturalArithmetic .add 6 151 157 164
  | 164=>.naturalArithmetic .add 7 132 157 165
  | 165=>.naturalArithmetic .add 8 128 157 166
  | 166=>.naturalArithmetic .add 9 157 157 167
  | 167=>.naturalArithmetic .add 10 157 157 168
  | 168=>.naturalArithmetic .add 11 157 157 169
  | 169=>.naturalArithmetic .add 12 157 157 170
  | 170=>.jump 3720
  | 180=>.naturalArithmetic .add 3 145 157 181
  | 181=>.naturalArithmetic .add 4 151 157 182
  | 182=>.copy 0 160 183
  | 183=>.copy 1 129 3770
  | 190=>.naturalEqual 9 157 191 290
  | 191=>.naturalArithmetic .add 0 128 157 192
  | 192=>.naturalArithmetic .add 3 144 157 193
  | 193=>.naturalArithmetic .add 4 151 157 194
  | 194=>.naturalArithmetic .add 5 152 157 3800
  | 200=>.naturalArithmetic .add 3 145 157 201
  | 201=>.naturalArithmetic .add 4 152 157 202
  | 202=>.copy 0 160 203
  | 203=>.copy 1 129 3900
  | 210=>.naturalEqual 9 157 211 290
  | 211=>.naturalArithmetic .add 48 128 157 212
  | 212=>.naturalArithmetic .add 49 152 157 213
  | 213=>.naturalArithmetic .add 50 153 157 214
  | 214=>.naturalArithmetic .add 51 154 157 215
  | 215=>.naturalArithmetic .add 52 155 157 216
  | 216=>.jump 4000
  | 220=>.naturalEqual 63 157 221 290
  | 221=>.naturalArithmetic .add 3 145 157 222
  | 222=>.naturalArithmetic .add 4 154 157 223
  | 223=>.copy 0 160 224
  | 224=>.copy 1 129 5510
  | 230=>.naturalEqual 9 157 231 290
  | 231=>.naturalArithmetic .add 3 145 157 232
  | 232=>.naturalArithmetic .add 4 153 157 233
  | 233=>.copy 0 160 234
  | 234=>.copy 1 129 5530
  | 240=>.naturalEqual 9 157 241 290
  | 241=>.naturalArithmetic .add 3 128 157 242
  | 242=>.naturalArithmetic .add 4 154 157 243
  | 243=>.naturalArithmetic .add 5 130 157 5600
  | 260=>.natural 133 1 5999
  | 290=>.natural 134 1 5999
  | _=>.halt 0

@[expose] def splitProgram : Program :=
  linkedProgram splitShape splitConstants splitFallback splitBlocks

instance : NeZero splitProgram.realRegisters := ⟨by decide⟩
instance : NeZero splitProgram.literals := ⟨by decide⟩

@[simp] theorem split_program_constants (i : Fin splitProgram.literals) :
    splitProgram.constants i=splitConstants i := rfl

theorem split_program_control (pc : Fin 6000) (hpc : pc.val<300 ∨ 5999≤pc.val) :
    splitProgram.code pc=splitFallback pc := by
  apply SchurFormal.NativeControl.Compiler.linkedCode_fallback (shape:=splitShape)
  intro block hblock j heq
  simp only [splitBlocks,List.mem_cons,List.not_mem_nil,or_false] at hblock
  rcases hblock with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv:=congrArg Fin.val heq
    change 300+j.val=pc.val at hv
    have hj : j.val<35 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 400+j.val=pc.val at hv
    have hj : j.val<2500 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3000+j.val=pc.val at hv
    have hj : j.val<11 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3020+j.val=pc.val at hv
    have hj : j.val<11 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3040+j.val=pc.val at hv
    have hj : j.val<19 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3060+j.val=pc.val at hv
    have hj : j.val<19 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3080+j.val=pc.val at hv
    have hj : j.val<13 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3100+j.val=pc.val at hv
    have hj : j.val<76 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3200+j.val=pc.val at hv
    have hj : j.val<450 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3700+j.val=pc.val at hv
    have hj : j.val<11 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3720+j.val=pc.val at hv
    have hj : j.val<41 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3770+j.val=pc.val at hv
    have hj : j.val<13 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3800+j.val=pc.val at hv
    have hj : j.val<81 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 3900+j.val=pc.val at hv
    have hj : j.val<13 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 4000+j.val=pc.val at hv
    have hj : j.val<1501 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 5510+j.val=pc.val at hv
    have hj : j.val<13 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 5530+j.val=pc.val at hv
    have hj : j.val<13 := j.isLt
    omega
  · have hv:=congrArg Fin.val heq
    change 5600+j.val=pc.val at hv
    have hj : j.val<41 := j.isLt
    omega

theorem split_program_return : splitProgram.code 5999=.halt 0 := by
  rw [split_program_control 5999 (by decide)]
  rfl

#print axioms split_program_control
#print axioms split_program_return
end SchurFormal.LocalSplitVM
