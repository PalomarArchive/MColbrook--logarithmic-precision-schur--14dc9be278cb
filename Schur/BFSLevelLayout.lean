module
public import Schur.BFSInitializationExecution
public import Schur.BoundaryScanProgram
public import Schur.CopyProgram
public import Schur.CellMidpointProgram
public import Schur.CellEndpointProgram
public import Schur.MarkerStoreProgram
public import Schur.FillProgram
public import Schur.StridedFillProgram
public import Schur.MaskProgram
public import Schur.AdjointProgram
public import Schur.MatrixMagnitudeProgram
public import Schur.MatrixMultiplyProgram
public import Schur.FiniteBlockExecution
public import Schur.NativeExpressionCompilerLink
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

/-- The numerical controller is a finite subroutine with the agreed private bank. -/
structure LocalSplitKernel where
  program : Program
  realRegisters : program.realRegisters=192
  naturalRegisters : program.extraNaturals+3=192
  returnLabel : Fin (program.extraLabels+1)
  returnBase : Fin (program.extraNaturals+3)
  returnCode : program.code returnLabel=.halt returnBase

@[expose] def levelShape (k : LocalSplitKernel) : ProgramShape where
  realRegisters := 224
  extraNaturals := 253
  extraLabels := 1200+k.program.extraLabels
  literals := k.program.literals+1

instance levelShape_realRegisters_neZero (k : LocalSplitKernel) : NeZero (levelShape k).realRegisters :=
  ⟨by change (224 : ℕ)≠0; decide⟩

@[expose] def levelConstants (k : LocalSplitKernel) (i : Fin (levelShape k).literals) : ℚ :=
  if h : i.val=0 then 0 else k.program.constants ⟨i.val-1,by
    have hi := i.isLt
    change i.val<k.program.literals+1 at hi
    omega⟩

@[expose] def boundaryRealBank (k : LocalSplitKernel) :
    Fin BoundaryScanVM.boundaryScanProgram.realRegisters ↪ Fin (levelShape k).realRegisters where
  toFun i := if i.val=0 then 8 else 16
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

@[expose] def levelFallback (k : LocalSplitKernel) (pc : Fin ((levelShape k).extraLabels+1)) :
    ShapeCode (levelShape k) :=
  match pc.val with
    | 0 => .natural 30 0 1
    | 1 => .natural 31 1 2
    | 2 => .natural 29 2 3
    | 3 => .natural 23 0 4
    | 4 => .naturalArithmetic .add 64 0 30 5
    | 5 => .naturalArithmetic .add 68 10 30 6
    | 6 => .naturalArithmetic .add 69 11 30 7
    | 7 => .naturalArithmetic .add 70 12 30 8
    | 8 => .naturalArithmetic .add 32 26 30 9
    | 9 => .store 32 8 10
    | 10 => .load 16 32 200
    | 11 => .natural 3 0 12
    | 12 => .naturalLess 3 0 13 1100
    | 13 => .naturalArithmetic .add 32 0 30 14
    | 14 => .naturalArithmetic .add 35 12 30 15
    | 15 => .naturalArithmetic .add 36 3 30 300
    | 16 => .naturalEqual 42 30 17 1198
    | 17 => .naturalArithmetic .add 4 40 30 18
    | 18 => .naturalArithmetic .sub 5 4 3 19
    | 19 => .naturalEqual 5 31 20 30
    | 20 => .naturalArithmetic .mul 32 0 3 21
    | 21 => .naturalArithmetic .add 32 32 3 22
    | 22 => .naturalArithmetic .mul 32 32 29 23
    | 23 => .naturalArithmetic .add 32 32 10 24
    | 24 => .store 32 9 26
    | 26 => .naturalArithmetic .add 3 4 30 27
    | 27 => .jump 12
    | 30 => .naturalArithmetic .add 35 5 30 31
    | 31 => .naturalArithmetic .add 36 5 30 32
    | 32 => .naturalArithmetic .add 37 9 30 33
    | 33 => .naturalArithmetic .add 38 14 30 34
    | 34 => .naturalArithmetic .add 39 0 30 35
    | 35 => .naturalArithmetic .add 40 5 30 36
    | 36 => .naturalArithmetic .add 41 3 30 37
    | 37 => .naturalArithmetic .add 42 3 30 38
    | 38 => .naturalArithmetic .add 43 30 30 39
    | 39 => .naturalArithmetic .add 44 30 30 40
    | 40 => .natural 24 0 330
    | 41 => .naturalArithmetic .mul 32 3 29 42
    | 42 => .naturalArithmetic .mul 32 32 29 43
    | 43 => .naturalArithmetic .add 32 32 13 44
    | 44 => .load 0 32 45
    | 45 => .naturalArithmetic .add 32 32 31 46
    | 46 => .load 1 32 47
    | 47 => .naturalArithmetic .add 32 32 31 48
    | 48 => .load 2 32 49
    | 49 => .naturalArithmetic .add 32 32 31 50
    | 50 => .load 3 32 51
    | 51 => .naturalArithmetic .add 35 22 30 52
    | 52 => .jump 380
    | 53 => .naturalArithmetic .add 192 5 30 54
    | 54 => .naturalArithmetic .add 193 14 30 55
    | 55 => .naturalArithmetic .add 194 15 30 56
    | 56 => .naturalArithmetic .add 195 16 30 57
    | 57 => .naturalArithmetic .add 199 7 30 58
    | 58 => .naturalArithmetic .add 200 17 30 59
    | 59 => .naturalArithmetic .add 201 18 30 60
    | 60 => .naturalArithmetic .add 202 19 30 61
    | 61 => .naturalArithmetic .add 203 20 30 62
    | 62 => .naturalArithmetic .add 204 21 30 63
    | 63 => .naturalArithmetic .add 207 22 30 64
    | 64 => .naturalArithmetic .add 32 26 30 65
    | 65 => .store 32 5 66
    | 66 => .load 160 32 67
    | 67 => .store 32 10 68
    | 68 => .load 161 32 69
    | 69 => .store 32 11 70
    | 70 => .load 162 32 71
    | 71 => .store 32 12 72
    | 72 => .load 163 32 73
    | 73 => .jump 1200
    | 74 => .naturalEqual 198 30 75 1198
    | 75 => .naturalArithmetic .add 6 196 30 76
    | 76 => .naturalLess 5 6 1198 77
    | 77 => .naturalArithmetic .add 7 199 30 78
    | 78 => .naturalEqual 197 30 90 79
    | 79 => .naturalArithmetic .mul 35 5 5 80
    | 80 => .naturalArithmetic .mul 35 35 29 81
    | 81 => .naturalArithmetic .add 36 15 30 82
    | 82 => .jump 440
    | 83 => .naturalArithmetic .add 35 5 30 84
    | 84 => .naturalArithmetic .add 36 15 30 85
    | 85 => .naturalArithmetic .add 37 5 31 86
    | 86 => .naturalArithmetic .mul 37 37 29 87
    | 87 => .jump 460
    | 90 => .naturalArithmetic .add 35 5 30 91
    | 91 => .naturalArithmetic .add 36 5 30 92
    | 92 => .naturalArithmetic .add 37 15 30 93
    | 93 => .naturalArithmetic .add 38 10 30 94
    | 94 => .naturalArithmetic .add 39 5 30 95
    | 95 => .naturalArithmetic .add 40 0 30 96
    | 96 => .naturalArithmetic .add 41 30 30 97
    | 97 => .naturalArithmetic .add 42 30 30 98
    | 98 => .naturalArithmetic .add 43 3 30 99
    | 99 => .naturalArithmetic .add 44 3 30 100
    | 100 => .natural 24 1 330
    | 101 => .naturalEqual 6 30 102 105
    | 102 => .natural 36 0 103
    | 103 => .natural 25 0 104
    | 104 => .naturalArithmetic .add 38 3 30 140
    | 105 => .naturalEqual 6 5 106 110
    | 106 => .natural 36 1 107
    | 107 => .natural 25 0 104
    | 110 => .naturalArithmetic .mul 32 3 29 111
    | 111 => .naturalArithmetic .mul 32 32 29 112
    | 112 => .naturalArithmetic .add 37 13 32 113
    | 113 => .naturalArithmetic .add 32 3 6 114
    | 114 => .naturalArithmetic .mul 32 32 29 115
    | 115 => .naturalArithmetic .mul 32 32 29 116
    | 116 => .naturalArithmetic .add 38 13 32 117
    | 117 => .naturalArithmetic .add 35 31 30 118
    | 118 => .naturalArithmetic .add 36 29 30 119
    | 119 => .naturalArithmetic .add 39 29 30 120
    | 120 => .naturalArithmetic .add 40 29 30 121
    | 121 => .naturalArithmetic .add 41 30 30 122
    | 122 => .naturalArithmetic .add 42 30 30 123
    | 123 => .naturalArithmetic .add 43 30 30 124
    | 124 => .naturalArithmetic .add 44 30 30 125
    | 125 => .natural 24 2 330
    | 126 => .natural 36 1 127
    | 127 => .natural 25 1 128
    | 128 => .naturalArithmetic .add 38 3 30 140
    | 140 => .naturalArithmetic .add 35 22 30 141
    | 141 => .naturalArithmetic .add 37 13 30 142
    | 142 => .jump 400
    | 143 => .naturalEqual 25 30 26 144
    | 144 => .naturalEqual 25 31 145 148
    | 145 => .natural 36 0 146
    | 146 => .natural 25 2 147
    | 147 => .naturalArithmetic .add 38 3 6 140
    | 148 => .naturalArithmetic .add 35 11 30 149
    | 149 => .naturalArithmetic .add 36 3 30 150
    | 150 => .naturalArithmetic .add 37 6 30 430
    | 151 => .naturalArithmetic .add 8 8 31 26
    | 190 => .naturalEqual 24 30 41 191
    | 191 => .naturalEqual 24 31 101 126
    | 1100 => .naturalArithmetic .mul 35 0 0 1101
    | 1101 => .naturalArithmetic .mul 35 35 29 1102
    | 1102 => .naturalArithmetic .add 36 10 30 1103
    | 1103 => .naturalArithmetic .add 32 26 30 1104
    | 1104 => .store 32 14 1105
    | 1105 => .load 16 32 1106
    | 1106 => .store 32 10 1107
    | 1107 => .load 17 32 1108
    | 1108 => .jump 700
    | 1109 => .naturalEqual 41 30 1110 1198
    | 1110 => .naturalArithmetic .add 32 0 30 1111
    | 1111 => .naturalArithmetic .add 35 54 30 1112
    | 1112 => .naturalArithmetic .add 36 10 30 1113
    | 1113 => .naturalArithmetic .add 37 55 30 800
    | 1114 => .naturalArithmetic .mul 35 0 0 1115
    | 1115 => .naturalArithmetic .mul 35 35 29 1116
    | 1116 => .naturalArithmetic .add 36 55 30 1117
    | 1117 => .naturalArithmetic .add 32 26 30 1118
    | 1118 => .store 32 14 1119
    | 1119 => .load 16 32 1120
    | 1120 => .store 32 10 1121
    | 1121 => .load 17 32 1122
    | 1122 => .jump 720
    | 1123 => .naturalEqual 41 30 1124 1198
    | 1124 => .naturalArithmetic .add 35 0 30 1125
    | 1125 => .naturalArithmetic .add 36 10 30 1126
    | 1126 => .naturalArithmetic .add 37 56 30 540
    | 1127 => .naturalArithmetic .add 32 0 30 1128
    | 1128 => .naturalArithmetic .add 35 56 30 1129
    | 1129 => .naturalArithmetic .add 36 9 30 1130
    | 1130 => .naturalArithmetic .add 37 52 30 900
    | 1131 => .naturalArithmetic .mul 35 0 0 1132
    | 1132 => .naturalArithmetic .mul 35 35 29 1133
    | 1133 => .naturalArithmetic .add 36 52 30 1134
    | 1134 => .naturalArithmetic .add 32 26 30 1135
    | 1135 => .store 32 14 1136
    | 1136 => .load 16 32 1137
    | 1137 => .store 32 10 1138
    | 1138 => .load 17 32 1139
    | 1139 => .jump 740
    | 1140 => .naturalEqual 41 30 1141 1198
    | 1141 => .naturalArithmetic .add 32 0 30 1142
    | 1142 => .naturalArithmetic .add 35 52 30 1143
    | 1143 => .naturalArithmetic .add 36 10 30 1144
    | 1144 => .naturalArithmetic .add 37 53 30 1000
    | 1145 => .naturalArithmetic .mul 35 0 0 1146
    | 1146 => .naturalArithmetic .mul 35 35 29 1147
    | 1147 => .naturalArithmetic .add 36 53 30 1148
    | 1148 => .naturalArithmetic .add 32 26 30 1149
    | 1149 => .store 32 14 1150
    | 1150 => .load 16 32 1151
    | 1151 => .store 32 10 1152
    | 1152 => .load 17 32 1153
    | 1153 => .jump 760
    | 1154 => .naturalEqual 41 30 1155 1198
    | 1155 => .naturalArithmetic .add 32 0 30 1156
    | 1156 => .naturalArithmetic .add 35 53 30 1157
    | 1157 => .naturalArithmetic .add 36 11 30 480
    | 1158 => .naturalArithmetic .add 57 9 30 1159
    | 1159 => .naturalArithmetic .add 9 53 30 1160
    | 1160 => .naturalArithmetic .add 53 57 30 1161
    | 1161 => .naturalArithmetic .add 57 54 30 1162
    | 1162 => .naturalArithmetic .add 54 55 30 1163
    | 1163 => .naturalArithmetic .add 55 57 30 1164
    | 1164 => .jump 1199
    | 1198 => .natural 23 1 1199
    | 1199 => .halt 30
    | _ => .halt 30

@[expose] def initializationBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := BFSInitializationVM.initializationProgram
  reals := labelOffset 16 (by change (16+2 : ℕ) ≤ 224; decide)
  naturals := labelOffset 64 (by change (64+36 : ℕ) ≤ 256; decide)
  labels := labelOffset 200 (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 90
  returnBase := 0
  returnCode := BFSInitializationVM.initialization_return
  continuation := 11

@[expose] def boundaryBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := BoundaryScanVM.boundaryScanProgram
  reals := boundaryRealBank k
  naturals := labelOffset 32 (by change (32+11 : ℕ) ≤ 256; decide)
  labels := labelOffset 300 (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 15
  returnBase := 8
  returnCode := rfl
  continuation := 16

@[expose] def copyBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := CopyVM.copyProgram
  reals := labelOffset 16 (by change (16+2 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+20 : ℕ) ≤ 256; decide)
  labels := labelOffset 330 (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 40
  returnBase := 6
  returnCode := rfl
  continuation := 190

@[expose] def midpointBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := CellMidpointVM.midpointProgram
  reals := labelOffset 0 (by change (0+6 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+5 : ℕ) ≤ 256; decide)
  labels := labelOffset 380 (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 6
  returnBase := 0
  returnCode := rfl
  continuation := 53

@[expose] def endpointBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := CellEndpointVM.endpointProgram
  reals := labelOffset 5 (by change (5+1 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+11 : ℕ) ≤ 256; decide)
  labels := labelOffset 400 (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 15
  returnBase := 0
  returnCode := rfl
  continuation := 143

@[expose] def markerBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := MarkerStoreVM.markerProgram
  reals := labelOffset 9 (by change (9+1 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+7 : ℕ) ≤ 256; decide)
  labels := labelOffset 430 (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 3
  returnBase := 0
  returnCode := rfl
  continuation := 151

@[expose] def identityFillBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := FillVM.fillProgram
  reals := labelOffset 8 (by change (8+1 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+8 : ℕ) ≤ 256; decide)
  labels := labelOffset 440 (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 10
  returnBase := 4
  returnCode := rfl
  continuation := 83

@[expose] def identityDiagonalBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := StridedFillVM.stridedFillProgram
  reals := labelOffset 9 (by change (9+1 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+9 : ℕ) ≤ 256; decide)
  labels := labelOffset 460 (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 10
  returnBase := 4
  returnCode := rfl
  continuation := 90

@[expose] def maskBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := MaskVM.maskProgram
  reals := labelOffset 16 (by change (16+2 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+12 : ℕ) ≤ 256; decide)
  labels := labelOffset 480 (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 50
  returnBase := 3
  returnCode := rfl
  continuation := 1158

@[expose] def adjointBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := AdjointVM.adjointProgram
  reals := labelOffset 16 (by change (16+3 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+14 : ℕ) ≤ 256; decide)
  labels := labelOffset 540 (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 40
  returnBase := 5
  returnCode := rfl
  continuation := 1127

@[expose] def guardYBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := MagnitudeScanVM.scanProgram
  reals := labelOffset 16 (by change (16+3 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+10 : ℕ) ≤ 256; decide)
  labels := labelOffset 700 (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (0 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 12
  returnBase := 0
  returnCode := rfl
  continuation := 1109

@[expose] def guardQBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := MagnitudeScanVM.scanProgram
  reals := labelOffset 16 (by change (16+3 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+10 : ℕ) ≤ 256; decide)
  labels := labelOffset 720 (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (0 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 12
  returnBase := 0
  returnCode := rfl
  continuation := 1123

@[expose] def guardLeftBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := MagnitudeScanVM.scanProgram
  reals := labelOffset 16 (by change (16+3 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+10 : ℕ) ≤ 256; decide)
  labels := labelOffset 740 (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (0 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 12
  returnBase := 0
  returnCode := rfl
  continuation := 1140

@[expose] def guardRawBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := MagnitudeScanVM.scanProgram
  reals := labelOffset 16 (by change (16+3 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+10 : ℕ) ≤ 256; decide)
  labels := labelOffset 760 (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (0 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 12
  returnBase := 0
  returnCode := rfl
  continuation := 1154

@[expose] def multiplyQBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := MultiplyVM.multiplyProgram
  reals := labelOffset 16 (by change (16+12 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+16 : ℕ) ≤ 256; decide)
  labels := labelOffset 800 (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 80
  returnBase := 5
  returnCode := rfl
  continuation := 1114

@[expose] def multiplyLeftBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := MultiplyVM.multiplyProgram
  reals := labelOffset 16 (by change (16+12 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+16 : ℕ) ≤ 256; decide)
  labels := labelOffset 900 (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 80
  returnBase := 5
  returnCode := rfl
  continuation := 1131

@[expose] def multiplyRawBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := MultiplyVM.multiplyProgram
  reals := labelOffset 16 (by change (16+12 : ℕ) ≤ 224; decide)
  naturals := labelOffset 32 (by change (32+16 : ℕ) ≤ 256; decide)
  labels := labelOffset 1000 (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 0 (by change (1 : ℕ) ≤ k.program.literals+1; omega)
  returnLabel := 80
  returnBase := 5
  returnCode := rfl
  continuation := 1145

@[expose] def numericalBlock (k : LocalSplitKernel) : FiniteBlock (levelShape k) where
  source := k.program
  reals := labelOffset 32 (by
    change 32+k.program.realRegisters ≤ 224
    rw [k.realRegisters])
  naturals := labelOffset 64 (by
    change 64+(k.program.extraNaturals+3) ≤ 256
    rw [k.naturalRegisters])
  labels := labelOffset 1200 (by change 1200+(k.program.extraLabels+1) ≤ 1200+k.program.extraLabels+1; omega)
  literals := labelOffset 1 (by change 1+k.program.literals ≤ k.program.literals+1; omega)
  returnLabel := k.returnLabel
  returnBase := k.returnBase
  returnCode := k.returnCode
  continuation := 74

@[expose] def levelBlocks (k : LocalSplitKernel) : List (FiniteBlock (levelShape k)) :=
  [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k]

@[expose] def levelProgram (k : LocalSplitKernel) : Program :=
  linkedProgram (levelShape k) (levelConstants k) (levelFallback k) (levelBlocks k)

instance levelProgram_realRegisters_neZero (k : LocalSplitKernel) : NeZero (levelProgram k).realRegisters :=
  ⟨by change (224 : ℕ)≠0; decide⟩

@[expose] def ControlPC (i : ℕ) : Prop := i<200 ∨ (1100 ≤ i ∧ i<1200)

theorem level_program_control (k : LocalSplitKernel)
    (pc : Fin ((levelShape k).extraLabels+1)) (hpc : ControlPC pc.val) :
    (levelProgram k).code pc=levelFallback k pc := by
  apply SchurFormal.NativeControl.Compiler.linkedCode_fallback (shape:=levelShape k)
  intro b hb i heq
  simp only [levelBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv := congrArg Fin.val heq
    change 200+i.val=pc.val at hv
    have hi : i.val<91 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 300+i.val=pc.val at hv
    have hi : i.val<16 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 330+i.val=pc.val at hv
    have hi : i.val<41 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 380+i.val=pc.val at hv
    have hi : i.val<7 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 400+i.val=pc.val at hv
    have hi : i.val<16 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 430+i.val=pc.val at hv
    have hi : i.val<4 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 440+i.val=pc.val at hv
    have hi : i.val<11 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 460+i.val=pc.val at hv
    have hi : i.val<11 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 480+i.val=pc.val at hv
    have hi : i.val<51 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 540+i.val=pc.val at hv
    have hi : i.val<41 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 700+i.val=pc.val at hv
    have hi : i.val<13 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 720+i.val=pc.val at hv
    have hi : i.val<13 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 740+i.val=pc.val at hv
    have hi : i.val<13 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 760+i.val=pc.val at hv
    have hi : i.val<13 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 800+i.val=pc.val at hv
    have hi : i.val<81 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 900+i.val=pc.val at hv
    have hi : i.val<81 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 1000+i.val=pc.val at hv
    have hi : i.val<81 := i.isLt
    dsimp [ControlPC] at hpc
    omega
  · have hv := congrArg Fin.val heq
    change 1200+i.val=pc.val at hv
    dsimp [ControlPC] at hpc
    omega
end SchurFormal.BFSLevelVM
