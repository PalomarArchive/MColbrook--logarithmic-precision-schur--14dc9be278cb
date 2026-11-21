module

public import Schur.SamplerWordPairExecution
public import Schur.NativePowerTwo
public import Schur.SamplerBinadeExecution
public import Schur.SamplerLogExecution
public import Schur.SamplerAtanExecution
public import Schur.SamplerTrigExecution
public import Schur.SamplerIntegerCutoff

/-! Concrete finite Gaussian entry code. The input controls are native20
(word width), native21 (series count) and native22 (radial exponent).
The result is real26+i*real27 and native23 is the exceptional-return flag.
Value, guard and cost refinement is supplied separately. -/

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational SchurFormal.SamplerWordPairVM SchurFormal.PowerTwoVM
open SchurFormal.SamplerBinadeVM SchurFormal.SamplerLogVM SchurFormal.SamplerAtanVM
open SchurFormal.SamplerTrigVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def entryShape : ProgramShape := ⟨32, 29, 410, 5⟩
instance entryShape_reals : NeZero entryShape.realRegisters := ⟨by decide⟩
instance entryShape_literals : NeZero entryShape.literals := ⟨by decide⟩

@[expose] def entryConstants (i : Fin 5) : ℚ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | _ => 16

@[expose] def makeEntryBlock (P : Program) (start : ℕ)
    (hL : start + (P.extraLabels + 1) ≤ 411)
    (ret : Fin (P.extraLabels + 1)) (base : Fin (P.extraNaturals + 3))
    (hret : P.code ret = .halt base) (next : Fin 411)
    (hR : P.realRegisters ≤ 32) (hN : P.extraNaturals + 3 ≤ 32) (hC : P.literals ≤ 5) :
    FiniteBlock entryShape where
  source := P
  reals := labelOffset 0 (by change 0 + P.realRegisters ≤ 32; omega)
  naturals := labelOffset 0 (by change 0 + (P.extraNaturals + 3) ≤ 32; omega)
  labels := labelOffset start hL
  literals := labelOffset 0 (by change 0 + P.literals ≤ 5; omega)
  returnLabel := ret
  returnBase := base
  returnCode := hret
  continuation := next

@[expose] def entryWords : FiniteBlock entryShape :=
  makeEntryBlock pairProgram 10 (by decide) 39 0
    (pair_code_outside 39 (Or.inr (Or.inr (by decide)))) 50
    (by decide) (by decide) (by decide)

@[expose] def entryPowerM : FiniteBlock entryShape :=
  makeEntryBlock powerProgram 60 (by decide) 7 5 rfl 68
    (by decide) (by decide) (by decide)

@[expose] def entryPowerD : FiniteBlock entryShape :=
  makeEntryBlock powerProgram 80 (by decide) 7 5 rfl 88
    (by decide) (by decide) (by decide)

@[expose] def entryBinade : FiniteBlock entryShape :=
  makeEntryBlock binadeProgram 100 (by decide) 21 0
    (binade_code_outside 21 (Or.inr (by decide))) 122
    (by decide) (by decide) (by decide)

@[expose] def entryLogV : FiniteBlock entryShape :=
  makeEntryBlock logProgram 130 (by decide) 26 0
    (log_code_outside 26 (Or.inr (by decide))) 157
    (by decide) (by decide) (by decide)

@[expose] def entryLogTwo : FiniteBlock entryShape :=
  makeEntryBlock logProgram 160 (by decide) 26 0
    (log_code_outside 26 (Or.inr (by decide))) 187
    (by decide) (by decide) (by decide)

@[expose] def entryAtanFive : FiniteBlock entryShape :=
  makeEntryBlock atanProgram 200 (by decide) 26 0
    (atan_code_outside 26 (Or.inr (by decide))) 227
    (by decide) (by decide) (by decide)

@[expose] def entryAtan239 : FiniteBlock entryShape :=
  makeEntryBlock atanProgram 230 (by decide) 26 0
    (atan_code_outside 26 (Or.inr (by decide))) 257
    (by decide) (by decide) (by decide)

@[expose] def entryCos : FiniteBlock entryShape :=
  makeEntryBlock trigProgram 270 (by decide) 28 0
    (trig_code_outside 28 (Or.inr (by decide))) 299
    (by decide) (by decide) (by decide)

@[expose] def entrySin : FiniteBlock entryShape :=
  makeEntryBlock trigProgram 310 (by decide) 28 0
    (trig_code_outside 28 (Or.inr (by decide))) 339
    (by decide) (by decide) (by decide)

@[expose] def entryBlocks : List (FiniteBlock entryShape) :=
  [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo,
    entryAtanFive, entryAtan239, entryCos, entrySin]

@[expose] def entryFallback (pc : Fin 411) : ShapeCode entryShape :=
  match pc.val with
  | 0 => .natural 17 0 1
  | 1 => .natural 16 1 2
  | 2 => .natural 23 0 3
  | 3 => .literal 26 0 4
  | 4 => .literal 27 0 5
  | 5 => .naturalArithmetic .add 3 20 17 10
  | 50 => .copy 8 2 51
  | 51 => .copy 9 3 52
  | 52 => .naturalArithmetic .add 18 11 17 53
  | 53 => .naturalArithmetic .add 19 12 17 54
  | 54 => .naturalArithmetic .add 3 20 17 60
  | 68 => .naturalArithmetic .add 24 5 17 69
  | 69 => .naturalArithmetic .sub 25 20 22 70
  | 70 => .naturalArithmetic .add 25 25 16 71
  | 71 => .naturalArithmetic .add 3 25 17 80
  | 88 => .naturalArithmetic .add 26 5 17 89
  | 89 => .naturalArithmetic .sub 27 24 26 90
  | 90 => .naturalLess 18 26 400 91
  | 91 => .naturalLess 27 18 400 92
  | 92 => .naturalArithmetic .add 11 18 17 93
  | 93 => .naturalArithmetic .add 12 20 17 100
  | 122 => .copy 10 0 123
  | 123 => .copy 11 2 124
  | 124 => .copy 5 10 125
  | 125 => .naturalArithmetic .add 4 21 17 130
  | 157 => .copy 12 2 158
  | 158 => .literal 5 2 159
  | 159 => .naturalArithmetic .add 4 21 17 160
  | 187 => .copy 13 2 188
  | 188 => .arithmetic .mul 14 11 13 189
  | 189 => .arithmetic .add 14 12 14 190
  | 190 => .literal 15 0 191
  | 191 => .arithmetic .sub 16 15 14 192
  | 192 => .less 15 16 193 400
  | 193 => .squareRoot 17 16 194
  | 194 => .natural 7 5 195
  | 195 => .naturalArithmetic .add 4 21 17 200
  | 227 => .copy 18 2 228
  | 228 => .natural 7 239 229
  | 229 => .naturalArithmetic .add 4 21 17 230
  | 257 => .copy 19 2 258
  | 258 => .literal 20 4 259
  | 259 => .arithmetic .mul 20 20 18 260
  | 260 => .literal 21 3 261
  | 261 => .arithmetic .mul 21 21 19 262
  | 262 => .arithmetic .sub 22 20 21 263
  | 263 => .literal 20 2 264
  | 264 => .arithmetic .mul 20 20 22 265
  | 265 => .arithmetic .mul 23 20 9 266
  | 266 => .copy 6 23 267
  | 267 => .natural 7 0 268
  | 268 => .naturalArithmetic .add 4 21 17 270
  | 299 => .copy 24 2 300
  | 300 => .copy 6 23 301
  | 301 => .natural 7 1 302
  | 302 => .naturalArithmetic .add 4 21 17 310
  | 339 => .copy 25 2 340
  | 340 => .arithmetic .mul 26 17 24 341
  | 341 => .arithmetic .mul 27 17 25 410
  | 400 => .natural 23 1 410
  | _ => .halt 0

@[expose] def entryProgram : Program :=
  linkedProgram entryShape entryConstants entryFallback entryBlocks

instance entryProgram_reals : NeZero entryProgram.realRegisters := ⟨by decide⟩
instance entryProgram_literals : NeZero entryProgram.literals := ⟨by decide⟩

/-- Main supplies the once-computed log2 and pi in real13 and real22.
The two overridden jumps preserve those stored values. -/
@[expose] def cachedEntryFallback (pc : Fin 411) : ShapeCode entryShape :=
  match pc.val with
  | 157 => .copy 12 2 188
  | 193 => .squareRoot 17 16 263
  | _ => entryFallback pc

@[expose] def cachedEntryProgram : Program :=
  linkedProgram entryShape entryConstants cachedEntryFallback entryBlocks

instance cachedEntryProgram_reals : NeZero cachedEntryProgram.realRegisters := ⟨by decide⟩
instance cachedEntryProgram_literals : NeZero cachedEntryProgram.literals := ⟨by decide⟩

/-- The once-per-run preparation shares the same checked scalar blocks.
It performs no random-bit instruction and returns log2 and pi in real13/22. -/
@[expose] def constantPrepFallback (pc : Fin 411) : ShapeCode entryShape :=
  match pc.val with
  | 0 => .natural 17 0 1
  | 1 => .literal 5 2 2
  | 2 => .naturalArithmetic .add 4 21 17 130
  | 157 => .copy 13 2 194
  | 262 => .arithmetic .sub 22 20 21 410
  | _ => entryFallback pc

@[expose] def constantPrepProgram : Program :=
  linkedProgram entryShape entryConstants constantPrepFallback entryBlocks

instance constantPrepProgram_reals : NeZero constantPrepProgram.realRegisters := ⟨by decide⟩
instance constantPrepProgram_literals : NeZero constantPrepProgram.literals := ⟨by decide⟩

end SchurFormal.SamplerEntryVM
