module
public import Schur.LocalSplitContext
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

@[simp] theorem split_code_0 : splitProgram.code 0=.natural 157 0 1 := by
  rw [split_program_control 0 (by decide)]
  rfl

@[simp] theorem split_code_1 : splitProgram.code 1=.natural 158 1 2 := by
  rw [split_program_control 1 (by decide)]
  rfl

@[simp] theorem split_code_2 : splitProgram.code 2=.natural 159 2 3 := by
  rw [split_program_control 2 (by decide)]
  rfl

@[simp] theorem split_code_3 : splitProgram.code 3=.natural 133 0 4 := by
  rw [split_program_control 3 (by decide)]
  rfl

@[simp] theorem split_code_4 : splitProgram.code 4=.natural 134 0 5 := by
  rw [split_program_control 4 (by decide)]
  rfl

@[simp] theorem split_code_5 : splitProgram.code 5=.naturalArithmetic .mul 145 128 128 6 := by
  rw [split_program_control 5 (by decide)]
  rfl

@[simp] theorem split_code_6 : splitProgram.code 6=.naturalArithmetic .mul 145 145 159 7 := by
  rw [split_program_control 6 (by decide)]
  rfl

@[simp] theorem split_code_7 : splitProgram.code 7=.naturalArithmetic .add 144 131 157 8 := by
  rw [split_program_control 7 (by decide)]
  rfl

@[simp] theorem split_code_8 : splitProgram.code 8=.naturalArithmetic .add 146 144 145 9 := by
  rw [split_program_control 8 (by decide)]
  rfl

@[simp] theorem split_code_9 : splitProgram.code 9=.naturalArithmetic .add 147 146 145 10 := by
  rw [split_program_control 9 (by decide)]
  rfl

@[simp] theorem split_code_10 : splitProgram.code 10=.naturalArithmetic .add 148 147 145 11 := by
  rw [split_program_control 10 (by decide)]
  rfl

@[simp] theorem split_code_11 : splitProgram.code 11=.natural 161 4 12 := by
  rw [split_program_control 11 (by decide)]
  rfl

@[simp] theorem split_code_12 : splitProgram.code 12=.naturalArithmetic .mul 165 128 161 13 := by
  rw [split_program_control 12 (by decide)]
  rfl

@[simp] theorem split_code_13 : splitProgram.code 13=.naturalArithmetic .add 149 148 145 14 := by
  rw [split_program_control 13 (by decide)]
  rfl

@[simp] theorem split_code_14 : splitProgram.code 14=.naturalArithmetic .add 149 149 165 15 := by
  rw [split_program_control 14 (by decide)]
  rfl

@[simp] theorem split_code_15 : splitProgram.code 15=.naturalArithmetic .add 151 146 157 16 := by
  rw [split_program_control 15 (by decide)]
  rfl

@[simp] theorem split_code_16 : splitProgram.code 16=.naturalArithmetic .add 152 147 157 17 := by
  rw [split_program_control 16 (by decide)]
  rfl

@[simp] theorem split_code_17 : splitProgram.code 17=.naturalArithmetic .add 153 148 157 18 := by
  rw [split_program_control 17 (by decide)]
  rfl

@[simp] theorem split_code_18 : splitProgram.code 18=.naturalArithmetic .add 154 148 145 19 := by
  rw [split_program_control 18 (by decide)]
  rfl

@[simp] theorem split_code_19 : splitProgram.code 19=.naturalArithmetic .add 155 154 145 20 := by
  rw [split_program_control 19 (by decide)]
  rfl

@[simp] theorem split_code_20 : splitProgram.code 20=.naturalArithmetic .add 155 155 165 21 := by
  rw [split_program_control 20 (by decide)]
  rfl

@[simp] theorem split_code_21 : splitProgram.code 21=.natural 162 10 22 := by
  rw [split_program_control 21 (by decide)]
  rfl

@[simp] theorem split_code_22 : splitProgram.code 22=.naturalArithmetic .mul 156 145 162 23 := by
  rw [split_program_control 22 (by decide)]
  rfl

@[simp] theorem split_code_23 : splitProgram.code 23=.naturalArithmetic .add 156 156 131 24 := by
  rw [split_program_control 23 (by decide)]
  rfl

@[simp] theorem split_code_24 : splitProgram.code 24=.natural 163 16 25 := by
  rw [split_program_control 24 (by decide)]
  rfl

@[simp] theorem split_code_25 : splitProgram.code 25=.naturalArithmetic .mul 165 128 163 26 := by
  rw [split_program_control 25 (by decide)]
  rfl

@[simp] theorem split_code_26 : splitProgram.code 26=.naturalArithmetic .add 156 156 165 27 := by
  rw [split_program_control 26 (by decide)]
  rfl

@[simp] theorem split_code_27 : splitProgram.code 27=.natural 164 20 28 := by
  rw [split_program_control 27 (by decide)]
  rfl

@[simp] theorem split_code_28 : splitProgram.code 28=.naturalArithmetic .mul 150 145 164 29 := by
  rw [split_program_control 28 (by decide)]
  rfl

@[simp] theorem split_code_29 : splitProgram.code 29=.naturalArithmetic .add 150 150 131 30 := by
  rw [split_program_control 29 (by decide)]
  rfl

@[simp] theorem split_code_30 : splitProgram.code 30=.naturalArithmetic .add 3 128 157 31 := by
  rw [split_program_control 30 (by decide)]
  rfl

@[simp] theorem split_code_31 : splitProgram.code 31=.naturalArithmetic .add 4 143 157 32 := by
  rw [split_program_control 31 (by decide)]
  rfl

@[simp] theorem split_code_32 : splitProgram.code 32=.naturalArithmetic .add 5 129 157 33 := by
  rw [split_program_control 32 (by decide)]
  rfl

@[simp] theorem split_code_33 : splitProgram.code 33=.naturalArithmetic .add 6 144 157 34 := by
  rw [split_program_control 33 (by decide)]
  rfl

@[simp] theorem split_code_34 : splitProgram.code 34=.copy 0 128 300 := by
  rw [split_program_control 34 (by decide)]
  rfl

@[simp] theorem split_code_50 : splitProgram.code 50=.naturalArithmetic .add 96 128 157 51 := by
  rw [split_program_control 50 (by decide)]
  rfl

@[simp] theorem split_code_51 : splitProgram.code 51=.naturalArithmetic .add 97 144 157 52 := by
  rw [split_program_control 51 (by decide)]
  rfl

@[simp] theorem split_code_52 : splitProgram.code 52=.naturalArithmetic .add 98 146 157 53 := by
  rw [split_program_control 52 (by decide)]
  rfl

@[simp] theorem split_code_53 : splitProgram.code 53=.naturalArithmetic .add 99 147 157 54 := by
  rw [split_program_control 53 (by decide)]
  rfl

@[simp] theorem split_code_54 : splitProgram.code 54=.naturalArithmetic .add 100 148 157 55 := by
  rw [split_program_control 54 (by decide)]
  rfl

@[simp] theorem split_code_55 : splitProgram.code 55=.naturalArithmetic .add 101 149 157 56 := by
  rw [split_program_control 55 (by decide)]
  rfl

@[simp] theorem split_code_56 : splitProgram.code 56=.naturalArithmetic .add 102 137 157 57 := by
  rw [split_program_control 56 (by decide)]
  rfl

@[simp] theorem split_code_57 : splitProgram.code 57=.literal 0 0 58 := by
  rw [split_program_control 57 (by decide)]
  rfl

@[simp] theorem split_code_58 : splitProgram.code 58=.arithmetic .sub 160 0 129 59 := by
  rw [split_program_control 58 (by decide)]
  rfl

@[simp] theorem split_code_59 : splitProgram.code 59=.copy 32 160 60 := by
  rw [split_program_control 59 (by decide)]
  rfl

@[simp] theorem split_code_60 : splitProgram.code 60=.copy 33 129 400 := by
  rw [split_program_control 60 (by decide)]
  rfl

@[simp] theorem split_code_65 : splitProgram.code 65=.naturalEqual 108 157 66 290 := by
  rw [split_program_control 65 (by decide)]
  rfl

@[simp] theorem split_code_66 : splitProgram.code 66=.naturalArithmetic .add 3 145 157 67 := by
  rw [split_program_control 66 (by decide)]
  rfl

@[simp] theorem split_code_67 : splitProgram.code 67=.naturalArithmetic .add 4 146 157 68 := by
  rw [split_program_control 67 (by decide)]
  rfl

@[simp] theorem split_code_68 : splitProgram.code 68=.literal 0 0 3000 := by
  rw [split_program_control 68 (by decide)]
  rfl

@[simp] theorem split_code_70 : splitProgram.code 70=.naturalArithmetic .add 3 128 157 71 := by
  rw [split_program_control 70 (by decide)]
  rfl

@[simp] theorem split_code_71 : splitProgram.code 71=.naturalArithmetic .add 4 146 157 72 := by
  rw [split_program_control 71 (by decide)]
  rfl

@[simp] theorem split_code_72 : splitProgram.code 72=.naturalArithmetic .add 5 128 158 73 := by
  rw [split_program_control 72 (by decide)]
  rfl

@[simp] theorem split_code_73 : splitProgram.code 73=.naturalArithmetic .mul 5 5 159 74 := by
  rw [split_program_control 73 (by decide)]
  rfl

@[simp] theorem split_code_74 : splitProgram.code 74=.literal 0 1 3020 := by
  rw [split_program_control 74 (by decide)]
  rfl

@[simp] theorem split_code_80 : splitProgram.code 80=.naturalArithmetic .add 3 145 157 81 := by
  rw [split_program_control 80 (by decide)]
  rfl

@[simp] theorem split_code_81 : splitProgram.code 81=.naturalArithmetic .add 4 146 157 82 := by
  rw [split_program_control 81 (by decide)]
  rfl

@[simp] theorem split_code_82 : splitProgram.code 82=.naturalArithmetic .add 5 144 157 83 := by
  rw [split_program_control 82 (by decide)]
  rfl

@[simp] theorem split_code_83 : splitProgram.code 83=.naturalArithmetic .add 6 144 157 84 := by
  rw [split_program_control 83 (by decide)]
  rfl

@[simp] theorem split_code_84 : splitProgram.code 84=.jump 3040 := by
  rw [split_program_control 84 (by decide)]
  rfl

@[simp] theorem split_code_90 : splitProgram.code 90=.naturalArithmetic .add 3 145 157 91 := by
  rw [split_program_control 90 (by decide)]
  rfl

@[simp] theorem split_code_91 : splitProgram.code 91=.naturalArithmetic .add 4 144 157 92 := by
  rw [split_program_control 91 (by decide)]
  rfl

@[simp] theorem split_code_92 : splitProgram.code 92=.naturalArithmetic .add 5 157 157 93 := by
  rw [split_program_control 92 (by decide)]
  rfl

@[simp] theorem split_code_93 : splitProgram.code 93=.naturalArithmetic .add 6 144 157 94 := by
  rw [split_program_control 93 (by decide)]
  rfl

@[simp] theorem split_code_94 : splitProgram.code 94=.literal 1 5 3060 := by
  rw [split_program_control 94 (by decide)]
  rfl

@[simp] theorem split_code_100 : splitProgram.code 100=.naturalArithmetic .add 3 145 157 101 := by
  rw [split_program_control 100 (by decide)]
  rfl

@[simp] theorem split_code_101 : splitProgram.code 101=.naturalArithmetic .add 4 144 157 102 := by
  rw [split_program_control 101 (by decide)]
  rfl

@[simp] theorem split_code_102 : splitProgram.code 102=.copy 0 160 103 := by
  rw [split_program_control 102 (by decide)]
  rfl

@[simp] theorem split_code_103 : splitProgram.code 103=.copy 1 129 3080 := by
  rw [split_program_control 103 (by decide)]
  rfl

@[simp] theorem split_code_110 : splitProgram.code 110=.naturalEqual 9 157 111 290 := by
  rw [split_program_control 110 (by decide)]
  rfl

@[simp] theorem split_code_111 : splitProgram.code 111=.naturalArithmetic .add 3 128 157 112 := by
  rw [split_program_control 111 (by decide)]
  rfl

@[simp] theorem split_code_112 : splitProgram.code 112=.naturalArithmetic .add 4 144 157 3100 := by
  rw [split_program_control 112 (by decide)]
  rfl

@[simp] theorem split_code_120 : splitProgram.code 120=.naturalEqual 8 157 121 290 := by
  rw [split_program_control 120 (by decide)]
  rfl

@[simp] theorem split_code_121 : splitProgram.code 121=.naturalArithmetic .add 132 9 157 122 := by
  rw [split_program_control 121 (by decide)]
  rfl

@[simp] theorem split_code_122 : splitProgram.code 122=.naturalEqual 132 157 260 123 := by
  rw [split_program_control 122 (by decide)]
  rfl

@[simp] theorem split_code_123 : splitProgram.code 123=.naturalEqual 132 128 260 130 := by
  rw [split_program_control 123 (by decide)]
  rfl

@[simp] theorem split_code_130 : splitProgram.code 130=.naturalArithmetic .mul 160 128 132 131 := by
  rw [split_program_control 130 (by decide)]
  rfl

@[simp] theorem split_code_131 : splitProgram.code 131=.naturalArithmetic .add 3 138 157 132 := by
  rw [split_program_control 131 (by decide)]
  rfl

@[simp] theorem split_code_132 : splitProgram.code 132=.naturalArithmetic .add 4 139 157 133 := by
  rw [split_program_control 132 (by decide)]
  rfl

@[simp] theorem split_code_133 : splitProgram.code 133=.naturalArithmetic .add 5 140 157 134 := by
  rw [split_program_control 133 (by decide)]
  rfl

@[simp] theorem split_code_134 : splitProgram.code 134=.naturalArithmetic .add 6 160 157 135 := by
  rw [split_program_control 134 (by decide)]
  rfl

@[simp] theorem split_code_135 : splitProgram.code 135=.naturalArithmetic .add 7 150 157 136 := by
  rw [split_program_control 135 (by decide)]
  rfl

@[simp] theorem split_code_136 : splitProgram.code 136=.naturalArithmetic .add 8 135 157 137 := by
  rw [split_program_control 136 (by decide)]
  rfl

@[simp] theorem split_code_137 : splitProgram.code 137=.naturalArithmetic .add 9 136 157 138 := by
  rw [split_program_control 137 (by decide)]
  rfl

@[simp] theorem split_code_138 : splitProgram.code 138=.naturalArithmetic .add 18 128 157 139 := by
  rw [split_program_control 138 (by decide)]
  rfl

@[simp] theorem split_code_139 : splitProgram.code 139=.naturalArithmetic .add 19 132 157 140 := by
  rw [split_program_control 139 (by decide)]
  rfl

@[simp] theorem split_code_140 : splitProgram.code 140=.copy 13 130 141 := by
  rw [split_program_control 140 (by decide)]
  rfl

@[simp] theorem split_code_141 : splitProgram.code 141=.copy 22 131 3200 := by
  rw [split_program_control 141 (by decide)]
  rfl

@[simp] theorem split_code_150 : splitProgram.code 150=.naturalEqual 15 157 151 290 := by
  rw [split_program_control 150 (by decide)]
  rfl

@[simp] theorem split_code_151 : splitProgram.code 151=.naturalArithmetic .add 135 8 157 152 := by
  rw [split_program_control 151 (by decide)]
  rfl

@[simp] theorem split_code_152 : splitProgram.code 152=.naturalArithmetic .add 3 145 157 153 := by
  rw [split_program_control 152 (by decide)]
  rfl

@[simp] theorem split_code_153 : splitProgram.code 153=.naturalArithmetic .add 4 151 157 154 := by
  rw [split_program_control 153 (by decide)]
  rfl

@[simp] theorem split_code_154 : splitProgram.code 154=.literal 0 0 3700 := by
  rw [split_program_control 154 (by decide)]
  rfl

@[simp] theorem split_code_160 : splitProgram.code 160=.naturalArithmetic .add 3 128 157 161 := by
  rw [split_program_control 160 (by decide)]
  rfl

@[simp] theorem split_code_161 : splitProgram.code 161=.naturalArithmetic .add 4 132 157 162 := by
  rw [split_program_control 161 (by decide)]
  rfl

@[simp] theorem split_code_162 : splitProgram.code 162=.naturalArithmetic .add 5 150 157 163 := by
  rw [split_program_control 162 (by decide)]
  rfl

@[simp] theorem split_code_163 : splitProgram.code 163=.naturalArithmetic .add 6 151 157 164 := by
  rw [split_program_control 163 (by decide)]
  rfl

@[simp] theorem split_code_164 : splitProgram.code 164=.naturalArithmetic .add 7 132 157 165 := by
  rw [split_program_control 164 (by decide)]
  rfl

@[simp] theorem split_code_165 : splitProgram.code 165=.naturalArithmetic .add 8 128 157 166 := by
  rw [split_program_control 165 (by decide)]
  rfl

@[simp] theorem split_code_166 : splitProgram.code 166=.naturalArithmetic .add 9 157 157 167 := by
  rw [split_program_control 166 (by decide)]
  rfl

@[simp] theorem split_code_167 : splitProgram.code 167=.naturalArithmetic .add 10 157 157 168 := by
  rw [split_program_control 167 (by decide)]
  rfl

@[simp] theorem split_code_168 : splitProgram.code 168=.naturalArithmetic .add 11 157 157 169 := by
  rw [split_program_control 168 (by decide)]
  rfl

@[simp] theorem split_code_169 : splitProgram.code 169=.naturalArithmetic .add 12 157 157 170 := by
  rw [split_program_control 169 (by decide)]
  rfl

@[simp] theorem split_code_170 : splitProgram.code 170=.jump 3720 := by
  rw [split_program_control 170 (by decide)]
  rfl

@[simp] theorem split_code_180 : splitProgram.code 180=.naturalArithmetic .add 3 145 157 181 := by
  rw [split_program_control 180 (by decide)]
  rfl

@[simp] theorem split_code_181 : splitProgram.code 181=.naturalArithmetic .add 4 151 157 182 := by
  rw [split_program_control 181 (by decide)]
  rfl

@[simp] theorem split_code_182 : splitProgram.code 182=.copy 0 160 183 := by
  rw [split_program_control 182 (by decide)]
  rfl

@[simp] theorem split_code_183 : splitProgram.code 183=.copy 1 129 3770 := by
  rw [split_program_control 183 (by decide)]
  rfl

@[simp] theorem split_code_190 : splitProgram.code 190=.naturalEqual 9 157 191 290 := by
  rw [split_program_control 190 (by decide)]
  rfl

@[simp] theorem split_code_191 : splitProgram.code 191=.naturalArithmetic .add 0 128 157 192 := by
  rw [split_program_control 191 (by decide)]
  rfl

@[simp] theorem split_code_192 : splitProgram.code 192=.naturalArithmetic .add 3 144 157 193 := by
  rw [split_program_control 192 (by decide)]
  rfl

@[simp] theorem split_code_193 : splitProgram.code 193=.naturalArithmetic .add 4 151 157 194 := by
  rw [split_program_control 193 (by decide)]
  rfl

@[simp] theorem split_code_194 : splitProgram.code 194=.naturalArithmetic .add 5 152 157 3800 := by
  rw [split_program_control 194 (by decide)]
  rfl

@[simp] theorem split_code_200 : splitProgram.code 200=.naturalArithmetic .add 3 145 157 201 := by
  rw [split_program_control 200 (by decide)]
  rfl

@[simp] theorem split_code_201 : splitProgram.code 201=.naturalArithmetic .add 4 152 157 202 := by
  rw [split_program_control 201 (by decide)]
  rfl

@[simp] theorem split_code_202 : splitProgram.code 202=.copy 0 160 203 := by
  rw [split_program_control 202 (by decide)]
  rfl

@[simp] theorem split_code_203 : splitProgram.code 203=.copy 1 129 3900 := by
  rw [split_program_control 203 (by decide)]
  rfl

@[simp] theorem split_code_210 : splitProgram.code 210=.naturalEqual 9 157 211 290 := by
  rw [split_program_control 210 (by decide)]
  rfl

@[simp] theorem split_code_211 : splitProgram.code 211=.naturalArithmetic .add 48 128 157 212 := by
  rw [split_program_control 211 (by decide)]
  rfl

@[simp] theorem split_code_212 : splitProgram.code 212=.naturalArithmetic .add 49 152 157 213 := by
  rw [split_program_control 212 (by decide)]
  rfl

@[simp] theorem split_code_213 : splitProgram.code 213=.naturalArithmetic .add 50 153 157 214 := by
  rw [split_program_control 213 (by decide)]
  rfl

@[simp] theorem split_code_214 : splitProgram.code 214=.naturalArithmetic .add 51 154 157 215 := by
  rw [split_program_control 214 (by decide)]
  rfl

@[simp] theorem split_code_215 : splitProgram.code 215=.naturalArithmetic .add 52 155 157 216 := by
  rw [split_program_control 215 (by decide)]
  rfl

@[simp] theorem split_code_216 : splitProgram.code 216=.jump 4000 := by
  rw [split_program_control 216 (by decide)]
  rfl

@[simp] theorem split_code_220 : splitProgram.code 220=.naturalEqual 63 157 221 290 := by
  rw [split_program_control 220 (by decide)]
  rfl

@[simp] theorem split_code_221 : splitProgram.code 221=.naturalArithmetic .add 3 145 157 222 := by
  rw [split_program_control 221 (by decide)]
  rfl

@[simp] theorem split_code_222 : splitProgram.code 222=.naturalArithmetic .add 4 154 157 223 := by
  rw [split_program_control 222 (by decide)]
  rfl

@[simp] theorem split_code_223 : splitProgram.code 223=.copy 0 160 224 := by
  rw [split_program_control 223 (by decide)]
  rfl

@[simp] theorem split_code_224 : splitProgram.code 224=.copy 1 129 5510 := by
  rw [split_program_control 224 (by decide)]
  rfl

@[simp] theorem split_code_230 : splitProgram.code 230=.naturalEqual 9 157 231 290 := by
  rw [split_program_control 230 (by decide)]
  rfl

@[simp] theorem split_code_231 : splitProgram.code 231=.naturalArithmetic .add 3 145 157 232 := by
  rw [split_program_control 231 (by decide)]
  rfl

@[simp] theorem split_code_232 : splitProgram.code 232=.naturalArithmetic .add 4 153 157 233 := by
  rw [split_program_control 232 (by decide)]
  rfl

@[simp] theorem split_code_233 : splitProgram.code 233=.copy 0 160 234 := by
  rw [split_program_control 233 (by decide)]
  rfl

@[simp] theorem split_code_234 : splitProgram.code 234=.copy 1 129 5530 := by
  rw [split_program_control 234 (by decide)]
  rfl

@[simp] theorem split_code_240 : splitProgram.code 240=.naturalEqual 9 157 241 290 := by
  rw [split_program_control 240 (by decide)]
  rfl

@[simp] theorem split_code_241 : splitProgram.code 241=.naturalArithmetic .add 3 128 157 242 := by
  rw [split_program_control 241 (by decide)]
  rfl

@[simp] theorem split_code_242 : splitProgram.code 242=.naturalArithmetic .add 4 154 157 243 := by
  rw [split_program_control 242 (by decide)]
  rfl

@[simp] theorem split_code_243 : splitProgram.code 243=.naturalArithmetic .add 5 130 157 5600 := by
  rw [split_program_control 243 (by decide)]
  rfl

@[simp] theorem split_code_260 : splitProgram.code 260=.natural 133 1 5999 := by
  rw [split_program_control 260 (by decide)]
  rfl

@[simp] theorem split_code_290 : splitProgram.code 290=.natural 134 1 5999 := by
  rw [split_program_control 290 (by decide)]
  rfl

theorem split_state_ext {s t : MachineState splitProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s;cases t;simp_all

#print axioms split_state_ext
end SchurFormal.LocalSplitVM
