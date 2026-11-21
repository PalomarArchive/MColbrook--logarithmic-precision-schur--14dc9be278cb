module
public import Schur.BFSDescriptorTrace
public import Schur.BFSLevelLinking
public import Schur.LinkedLabelFlow
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 2600000
set_option maxRecDepth 65536
set_option maxErrors 4
variable {k : LocalSplitKernel}

@[expose] def SuffixTraceLabel {L:ℕ} (pc:Fin L):Prop:=480≤pc.val ∧pc.val<1200

theorem suffix_fallback_literal_1100 (k:LocalSplitKernel):
    levelFallback k ⟨1100,by change 1100<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .mul 35 0 0 1101:=by rfl

theorem suffix_fallback_literal_1101 (k:LocalSplitKernel):
    levelFallback k ⟨1101,by change 1101<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .mul 35 35 29 1102:=by rfl

theorem suffix_fallback_literal_1102 (k:LocalSplitKernel):
    levelFallback k ⟨1102,by change 1102<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 36 10 30 1103:=by rfl

theorem suffix_fallback_literal_1103 (k:LocalSplitKernel):
    levelFallback k ⟨1103,by change 1103<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 32 26 30 1104:=by rfl

theorem suffix_fallback_literal_1104 (k:LocalSplitKernel):
    levelFallback k ⟨1104,by change 1104<1200+k.program.extraLabels+1;omega⟩=.store 32 14 1105:=by rfl

theorem suffix_fallback_literal_1105 (k:LocalSplitKernel):
    levelFallback k ⟨1105,by change 1105<1200+k.program.extraLabels+1;omega⟩=.load 16 32 1106:=by rfl

theorem suffix_fallback_literal_1106 (k:LocalSplitKernel):
    levelFallback k ⟨1106,by change 1106<1200+k.program.extraLabels+1;omega⟩=.store 32 10 1107:=by rfl

theorem suffix_fallback_literal_1107 (k:LocalSplitKernel):
    levelFallback k ⟨1107,by change 1107<1200+k.program.extraLabels+1;omega⟩=.load 17 32 1108:=by rfl

theorem suffix_fallback_literal_1108 (k:LocalSplitKernel):
    levelFallback k ⟨1108,by change 1108<1200+k.program.extraLabels+1;omega⟩=.jump 700:=by rfl

theorem suffix_fallback_literal_1109 (k:LocalSplitKernel):
    levelFallback k ⟨1109,by change 1109<1200+k.program.extraLabels+1;omega⟩=.naturalEqual 41 30 1110 1198:=by rfl

theorem suffix_fallback_literal_1110 (k:LocalSplitKernel):
    levelFallback k ⟨1110,by change 1110<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 32 0 30 1111:=by rfl

theorem suffix_fallback_literal_1111 (k:LocalSplitKernel):
    levelFallback k ⟨1111,by change 1111<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 35 54 30 1112:=by rfl

theorem suffix_fallback_literal_1112 (k:LocalSplitKernel):
    levelFallback k ⟨1112,by change 1112<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 36 10 30 1113:=by rfl

theorem suffix_fallback_literal_1113 (k:LocalSplitKernel):
    levelFallback k ⟨1113,by change 1113<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 37 55 30 800:=by rfl

theorem suffix_fallback_literal_1114 (k:LocalSplitKernel):
    levelFallback k ⟨1114,by change 1114<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .mul 35 0 0 1115:=by rfl

theorem suffix_fallback_literal_1115 (k:LocalSplitKernel):
    levelFallback k ⟨1115,by change 1115<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .mul 35 35 29 1116:=by rfl

theorem suffix_fallback_literal_1116 (k:LocalSplitKernel):
    levelFallback k ⟨1116,by change 1116<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 36 55 30 1117:=by rfl

theorem suffix_fallback_literal_1117 (k:LocalSplitKernel):
    levelFallback k ⟨1117,by change 1117<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 32 26 30 1118:=by rfl

theorem suffix_fallback_literal_1118 (k:LocalSplitKernel):
    levelFallback k ⟨1118,by change 1118<1200+k.program.extraLabels+1;omega⟩=.store 32 14 1119:=by rfl

theorem suffix_fallback_literal_1119 (k:LocalSplitKernel):
    levelFallback k ⟨1119,by change 1119<1200+k.program.extraLabels+1;omega⟩=.load 16 32 1120:=by rfl

theorem suffix_fallback_literal_1120 (k:LocalSplitKernel):
    levelFallback k ⟨1120,by change 1120<1200+k.program.extraLabels+1;omega⟩=.store 32 10 1121:=by rfl

theorem suffix_fallback_literal_1121 (k:LocalSplitKernel):
    levelFallback k ⟨1121,by change 1121<1200+k.program.extraLabels+1;omega⟩=.load 17 32 1122:=by rfl

theorem suffix_fallback_literal_1122 (k:LocalSplitKernel):
    levelFallback k ⟨1122,by change 1122<1200+k.program.extraLabels+1;omega⟩=.jump 720:=by rfl

theorem suffix_fallback_literal_1123 (k:LocalSplitKernel):
    levelFallback k ⟨1123,by change 1123<1200+k.program.extraLabels+1;omega⟩=.naturalEqual 41 30 1124 1198:=by rfl

theorem suffix_fallback_literal_1124 (k:LocalSplitKernel):
    levelFallback k ⟨1124,by change 1124<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 35 0 30 1125:=by rfl

theorem suffix_fallback_literal_1125 (k:LocalSplitKernel):
    levelFallback k ⟨1125,by change 1125<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 36 10 30 1126:=by rfl

theorem suffix_fallback_literal_1126 (k:LocalSplitKernel):
    levelFallback k ⟨1126,by change 1126<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 37 56 30 540:=by rfl

theorem suffix_fallback_literal_1127 (k:LocalSplitKernel):
    levelFallback k ⟨1127,by change 1127<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 32 0 30 1128:=by rfl

theorem suffix_fallback_literal_1128 (k:LocalSplitKernel):
    levelFallback k ⟨1128,by change 1128<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 35 56 30 1129:=by rfl

theorem suffix_fallback_literal_1129 (k:LocalSplitKernel):
    levelFallback k ⟨1129,by change 1129<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 36 9 30 1130:=by rfl

theorem suffix_fallback_literal_1130 (k:LocalSplitKernel):
    levelFallback k ⟨1130,by change 1130<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 37 52 30 900:=by rfl

theorem suffix_fallback_literal_1131 (k:LocalSplitKernel):
    levelFallback k ⟨1131,by change 1131<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .mul 35 0 0 1132:=by rfl

theorem suffix_fallback_literal_1132 (k:LocalSplitKernel):
    levelFallback k ⟨1132,by change 1132<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .mul 35 35 29 1133:=by rfl

theorem suffix_fallback_literal_1133 (k:LocalSplitKernel):
    levelFallback k ⟨1133,by change 1133<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 36 52 30 1134:=by rfl

theorem suffix_fallback_literal_1134 (k:LocalSplitKernel):
    levelFallback k ⟨1134,by change 1134<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 32 26 30 1135:=by rfl

theorem suffix_fallback_literal_1135 (k:LocalSplitKernel):
    levelFallback k ⟨1135,by change 1135<1200+k.program.extraLabels+1;omega⟩=.store 32 14 1136:=by rfl

theorem suffix_fallback_literal_1136 (k:LocalSplitKernel):
    levelFallback k ⟨1136,by change 1136<1200+k.program.extraLabels+1;omega⟩=.load 16 32 1137:=by rfl

theorem suffix_fallback_literal_1137 (k:LocalSplitKernel):
    levelFallback k ⟨1137,by change 1137<1200+k.program.extraLabels+1;omega⟩=.store 32 10 1138:=by rfl

theorem suffix_fallback_literal_1138 (k:LocalSplitKernel):
    levelFallback k ⟨1138,by change 1138<1200+k.program.extraLabels+1;omega⟩=.load 17 32 1139:=by rfl

theorem suffix_fallback_literal_1139 (k:LocalSplitKernel):
    levelFallback k ⟨1139,by change 1139<1200+k.program.extraLabels+1;omega⟩=.jump 740:=by rfl

theorem suffix_fallback_literal_1140 (k:LocalSplitKernel):
    levelFallback k ⟨1140,by change 1140<1200+k.program.extraLabels+1;omega⟩=.naturalEqual 41 30 1141 1198:=by rfl

theorem suffix_fallback_literal_1141 (k:LocalSplitKernel):
    levelFallback k ⟨1141,by change 1141<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 32 0 30 1142:=by rfl

theorem suffix_fallback_literal_1142 (k:LocalSplitKernel):
    levelFallback k ⟨1142,by change 1142<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 35 52 30 1143:=by rfl

theorem suffix_fallback_literal_1143 (k:LocalSplitKernel):
    levelFallback k ⟨1143,by change 1143<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 36 10 30 1144:=by rfl

theorem suffix_fallback_literal_1144 (k:LocalSplitKernel):
    levelFallback k ⟨1144,by change 1144<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 37 53 30 1000:=by rfl

theorem suffix_fallback_literal_1145 (k:LocalSplitKernel):
    levelFallback k ⟨1145,by change 1145<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .mul 35 0 0 1146:=by rfl

theorem suffix_fallback_literal_1146 (k:LocalSplitKernel):
    levelFallback k ⟨1146,by change 1146<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .mul 35 35 29 1147:=by rfl

theorem suffix_fallback_literal_1147 (k:LocalSplitKernel):
    levelFallback k ⟨1147,by change 1147<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 36 53 30 1148:=by rfl

theorem suffix_fallback_literal_1148 (k:LocalSplitKernel):
    levelFallback k ⟨1148,by change 1148<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 32 26 30 1149:=by rfl

theorem suffix_fallback_literal_1149 (k:LocalSplitKernel):
    levelFallback k ⟨1149,by change 1149<1200+k.program.extraLabels+1;omega⟩=.store 32 14 1150:=by rfl

theorem suffix_fallback_literal_1150 (k:LocalSplitKernel):
    levelFallback k ⟨1150,by change 1150<1200+k.program.extraLabels+1;omega⟩=.load 16 32 1151:=by rfl

theorem suffix_fallback_literal_1151 (k:LocalSplitKernel):
    levelFallback k ⟨1151,by change 1151<1200+k.program.extraLabels+1;omega⟩=.store 32 10 1152:=by rfl

theorem suffix_fallback_literal_1152 (k:LocalSplitKernel):
    levelFallback k ⟨1152,by change 1152<1200+k.program.extraLabels+1;omega⟩=.load 17 32 1153:=by rfl

theorem suffix_fallback_literal_1153 (k:LocalSplitKernel):
    levelFallback k ⟨1153,by change 1153<1200+k.program.extraLabels+1;omega⟩=.jump 760:=by rfl

theorem suffix_fallback_literal_1154 (k:LocalSplitKernel):
    levelFallback k ⟨1154,by change 1154<1200+k.program.extraLabels+1;omega⟩=.naturalEqual 41 30 1155 1198:=by rfl

theorem suffix_fallback_literal_1155 (k:LocalSplitKernel):
    levelFallback k ⟨1155,by change 1155<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 32 0 30 1156:=by rfl

theorem suffix_fallback_literal_1156 (k:LocalSplitKernel):
    levelFallback k ⟨1156,by change 1156<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 35 53 30 1157:=by rfl

theorem suffix_fallback_literal_1157 (k:LocalSplitKernel):
    levelFallback k ⟨1157,by change 1157<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 36 11 30 480:=by rfl

theorem suffix_fallback_literal_1158 (k:LocalSplitKernel):
    levelFallback k ⟨1158,by change 1158<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 57 9 30 1159:=by rfl

theorem suffix_fallback_literal_1159 (k:LocalSplitKernel):
    levelFallback k ⟨1159,by change 1159<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 9 53 30 1160:=by rfl

theorem suffix_fallback_literal_1160 (k:LocalSplitKernel):
    levelFallback k ⟨1160,by change 1160<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 53 57 30 1161:=by rfl

theorem suffix_fallback_literal_1161 (k:LocalSplitKernel):
    levelFallback k ⟨1161,by change 1161<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 57 54 30 1162:=by rfl

theorem suffix_fallback_literal_1162 (k:LocalSplitKernel):
    levelFallback k ⟨1162,by change 1162<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 54 55 30 1163:=by rfl

theorem suffix_fallback_literal_1163 (k:LocalSplitKernel):
    levelFallback k ⟨1163,by change 1163<1200+k.program.extraLabels+1;omega⟩=.naturalArithmetic .add 55 57 30 1164:=by rfl

theorem suffix_fallback_literal_1164 (k:LocalSplitKernel):
    levelFallback k ⟨1164,by change 1164<1200+k.program.extraLabels+1;omega⟩=.jump 1199:=by rfl

theorem suffix_fallback_literal_1198 (k:LocalSplitKernel):
    levelFallback k ⟨1198,by change 1198<1200+k.program.extraLabels+1;omega⟩=.natural 23 1 1199:=by rfl

theorem suffix_fallback_literal_1199 (k:LocalSplitKernel):
    levelFallback k ⟨1199,by change 1199<1200+k.program.extraLabels+1;omega⟩=.halt 30:=by rfl

theorem suffix_trace_fallback (pc:Fin (1200+k.program.extraLabels+1)) (h:SuffixTraceLabel pc):
    InstructionLabelsSafe (R:=224) (N:=256) (L:=1200+k.program.extraLabels+1) (K:=k.program.literals+1) SuffixTraceLabel (levelFallback k pc):=by
  rcases pc with ⟨value,valid⟩
  have large:480≤value:=h.1
  have small:value<1200:=h.2
  have modulo(i:ℕ)(hi:i<1200):i%(1200+k.program.extraLabels+1)=i:=Nat.mod_eq_of_lt (by omega)
  interval_cases value <;> first
  | exact True.intro
  | (first
     | rw [suffix_fallback_literal_1100 k]
     | rw [suffix_fallback_literal_1101 k]
     | rw [suffix_fallback_literal_1102 k]
     | rw [suffix_fallback_literal_1103 k]
     | rw [suffix_fallback_literal_1104 k]
     | rw [suffix_fallback_literal_1105 k]
     | rw [suffix_fallback_literal_1106 k]
     | rw [suffix_fallback_literal_1107 k]
     | rw [suffix_fallback_literal_1108 k]
     | rw [suffix_fallback_literal_1109 k]
     | rw [suffix_fallback_literal_1110 k]
     | rw [suffix_fallback_literal_1111 k]
     | rw [suffix_fallback_literal_1112 k]
     | rw [suffix_fallback_literal_1113 k]
     | rw [suffix_fallback_literal_1114 k]
     | rw [suffix_fallback_literal_1115 k]
     | rw [suffix_fallback_literal_1116 k]
     | rw [suffix_fallback_literal_1117 k]
     | rw [suffix_fallback_literal_1118 k]
     | rw [suffix_fallback_literal_1119 k]
     | rw [suffix_fallback_literal_1120 k]
     | rw [suffix_fallback_literal_1121 k]
     | rw [suffix_fallback_literal_1122 k]
     | rw [suffix_fallback_literal_1123 k]
     | rw [suffix_fallback_literal_1124 k]
     | rw [suffix_fallback_literal_1125 k]
     | rw [suffix_fallback_literal_1126 k]
     | rw [suffix_fallback_literal_1127 k]
     | rw [suffix_fallback_literal_1128 k]
     | rw [suffix_fallback_literal_1129 k]
     | rw [suffix_fallback_literal_1130 k]
     | rw [suffix_fallback_literal_1131 k]
     | rw [suffix_fallback_literal_1132 k]
     | rw [suffix_fallback_literal_1133 k]
     | rw [suffix_fallback_literal_1134 k]
     | rw [suffix_fallback_literal_1135 k]
     | rw [suffix_fallback_literal_1136 k]
     | rw [suffix_fallback_literal_1137 k]
     | rw [suffix_fallback_literal_1138 k]
     | rw [suffix_fallback_literal_1139 k]
     | rw [suffix_fallback_literal_1140 k]
     | rw [suffix_fallback_literal_1141 k]
     | rw [suffix_fallback_literal_1142 k]
     | rw [suffix_fallback_literal_1143 k]
     | rw [suffix_fallback_literal_1144 k]
     | rw [suffix_fallback_literal_1145 k]
     | rw [suffix_fallback_literal_1146 k]
     | rw [suffix_fallback_literal_1147 k]
     | rw [suffix_fallback_literal_1148 k]
     | rw [suffix_fallback_literal_1149 k]
     | rw [suffix_fallback_literal_1150 k]
     | rw [suffix_fallback_literal_1151 k]
     | rw [suffix_fallback_literal_1152 k]
     | rw [suffix_fallback_literal_1153 k]
     | rw [suffix_fallback_literal_1154 k]
     | rw [suffix_fallback_literal_1155 k]
     | rw [suffix_fallback_literal_1156 k]
     | rw [suffix_fallback_literal_1157 k]
     | rw [suffix_fallback_literal_1158 k]
     | rw [suffix_fallback_literal_1159 k]
     | rw [suffix_fallback_literal_1160 k]
     | rw [suffix_fallback_literal_1161 k]
     | rw [suffix_fallback_literal_1162 k]
     | rw [suffix_fallback_literal_1163 k]
     | rw [suffix_fallback_literal_1164 k]
     | rw [suffix_fallback_literal_1198 k]
     | rw [suffix_fallback_literal_1199 k]
     all_goals simp only [InstructionLabelsSafe,SuffixTraceLabel]
     all_goals simp [modulo])

theorem suffix_trace_block_all (b:FiniteBlock (levelShape k))
    (mapped:∀pc,SuffixTraceLabel (b.labels pc)) (continuation:SuffixTraceLabel b.continuation)
    (pc:Fin (b.source.extraLabels+1)):
    InstructionLabelsSafe SuffixTraceLabel (blockBody b pc):=by
  unfold blockBody
  split
  · exact continuation
  · exact renameInstruction_labels_safe b.reals b.naturals b.labels b.literals SuffixTraceLabel mapped _

theorem suffix_trace_block (b:FiniteBlock (levelShape k)) (hb:b∈levelBlocks k)
    (pc:Fin (b.source.extraLabels+1)) (h:SuffixTraceLabel (b.labels pc)):
    InstructionLabelsSafe SuffixTraceLabel (blockBody b pc):=by
  simp only [levelBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have bound:pc.val<91:=pc.isLt
    change 480≤200+pc.val ∧200+pc.val<1200 at h
    omega
  · have bound:pc.val<16:=pc.isLt
    change 480≤300+pc.val ∧300+pc.val<1200 at h
    omega
  · have bound:pc.val<41:=pc.isLt
    change 480≤330+pc.val ∧330+pc.val<1200 at h
    omega
  · have bound:pc.val<7:=pc.isLt
    change 480≤380+pc.val ∧380+pc.val<1200 at h
    omega
  · have bound:pc.val<16:=pc.isLt
    change 480≤400+pc.val ∧400+pc.val<1200 at h
    omega
  · have bound:pc.val<4:=pc.isLt
    change 480≤430+pc.val ∧430+pc.val<1200 at h
    omega
  · have bound:pc.val<11:=pc.isLt
    change 480≤440+pc.val ∧440+pc.val<1200 at h
    omega
  · have bound:pc.val<11:=pc.isLt
    change 480≤460+pc.val ∧460+pc.val<1200 at h
    omega
  · apply suffix_trace_block_all
    · intro i
      have bound:i.val<51:=i.isLt
      change 480≤480+i.val ∧480+i.val<1200
      omega
    · change 480≤1158%(1200+k.program.extraLabels+1) ∧1158%(1200+k.program.extraLabels+1)<1200
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
  · apply suffix_trace_block_all
    · intro i
      have bound:i.val<41:=i.isLt
      change 480≤540+i.val ∧540+i.val<1200
      omega
    · change 480≤1127%(1200+k.program.extraLabels+1) ∧1127%(1200+k.program.extraLabels+1)<1200
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
  · apply suffix_trace_block_all
    · intro i
      have bound:i.val<13:=i.isLt
      change 480≤700+i.val ∧700+i.val<1200
      omega
    · change 480≤1109%(1200+k.program.extraLabels+1) ∧1109%(1200+k.program.extraLabels+1)<1200
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
  · apply suffix_trace_block_all
    · intro i
      have bound:i.val<13:=i.isLt
      change 480≤720+i.val ∧720+i.val<1200
      omega
    · change 480≤1123%(1200+k.program.extraLabels+1) ∧1123%(1200+k.program.extraLabels+1)<1200
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
  · apply suffix_trace_block_all
    · intro i
      have bound:i.val<13:=i.isLt
      change 480≤740+i.val ∧740+i.val<1200
      omega
    · change 480≤1140%(1200+k.program.extraLabels+1) ∧1140%(1200+k.program.extraLabels+1)<1200
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
  · apply suffix_trace_block_all
    · intro i
      have bound:i.val<13:=i.isLt
      change 480≤760+i.val ∧760+i.val<1200
      omega
    · change 480≤1154%(1200+k.program.extraLabels+1) ∧1154%(1200+k.program.extraLabels+1)<1200
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
  · apply suffix_trace_block_all
    · intro i
      have bound:i.val<81:=i.isLt
      change 480≤800+i.val ∧800+i.val<1200
      omega
    · change 480≤1114%(1200+k.program.extraLabels+1) ∧1114%(1200+k.program.extraLabels+1)<1200
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
  · apply suffix_trace_block_all
    · intro i
      have bound:i.val<81:=i.isLt
      change 480≤900+i.val ∧900+i.val<1200
      omega
    · change 480≤1131%(1200+k.program.extraLabels+1) ∧1131%(1200+k.program.extraLabels+1)<1200
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
  · apply suffix_trace_block_all
    · intro i
      have bound:i.val<81:=i.isLt
      change 480≤1000+i.val ∧1000+i.val<1200
      omega
    · change 480≤1145%(1200+k.program.extraLabels+1) ∧1145%(1200+k.program.extraLabels+1)<1200
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
  · have bound:pc.val<k.program.extraLabels+1:=pc.isLt
    change 480≤1200+pc.val ∧1200+pc.val<1200 at h
    omega

theorem suffix_trace_code (pc:Fin ((levelProgram k).extraLabels+1)) (h:SuffixTraceLabel pc):
    InstructionLabelsSafe SuffixTraceLabel ((levelProgram k).code pc):=by
  exact linkedCode_labels_safe (levelFallback k) (levelBlocks k) SuffixTraceLabel
    suffix_trace_fallback suffix_trace_block pc h

theorem suffix_trace_labels {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (levelProgram k)) (h:SuffixTraceLabel s.pc) (steps:ℕ):
    SuffixTraceLabel (runFrom (levelProgram k) A tape s steps).pc:=by
  induction steps with
  | zero=>exact h
  | succ steps ih=>
    exact transition_pc_safe A tape (runFrom (levelProgram k) A tape s steps) SuffixTraceLabel ih
      (suffix_trace_code _ ih)

theorem suffix_trace_zero {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState actualLevelProgram) (h:SuffixTraceLabel s.pc) (wordBits steps:ℕ):
    traceSum levelDescriptorCharge A tape s steps=0 ∧
    traceAll (levelDescriptorFits wordBits cap) A tape s steps:=by
  have none:∀i,i<steps → (runFrom actualLevelProgram A tape s i).pc≠4419:=by
    intro i _ equal
    have bound:=suffix_trace_labels (k:=actualLocalSplitKernel) A tape s h i
    change SuffixTraceLabel (runFrom actualLevelProgram A tape s i).pc at bound
    rw [equal] at bound
    change 480≤(4419:ℕ) ∧4419<1200 at bound
    omega
  exact ⟨traceSum_zero_of_no_hook 4419 192 196 A tape s steps none,
    traceAll_fits_of_no_hook 4419 192 196 wordBits A tape s steps none⟩

end SchurFormal.BFSLevelVM
