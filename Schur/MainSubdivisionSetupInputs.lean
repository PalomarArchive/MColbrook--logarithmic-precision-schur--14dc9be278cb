module
public import Schur.MainSubdivisionSetupProperties
public import Schur.MainInitialRun
public import Schur.MainSweepSuffixLayout
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

/-- Raw repeat entry. The repeat controller itself initializes the flag,
zero/one/two native constants and the horizontal selector. -/
structure MainSubdivisionInputs (s : MachineState mainProgram) (n kd kp : ℕ) : Prop where
  context : MainScheduleContext s n kd kp
  pc : s.pc=mainEmbedding_9.labels 0
  order : s.naturals (mainN 0)=n
  entries : s.naturals (mainN 7)=n*n
  blocks : s.naturals (mainN 8)=1
  schur : s.naturals (mainN 9)=BFSHeap.base n .schur
  frame : s.naturals (mainN 10)=BFSHeap.base n .frame
  markers : s.naturals (mainN 11)=BFSHeap.base n .markers
  snapshot : s.naturals (mainN 12)=BFSHeap.base n .snapshot
  cells : s.naturals (mainN 13)=BFSHeap.base n .cells
  compact : s.naturals (mainN 14)=BFSHeap.base n .compact
  localBasis : s.naturals (mainN 15)=BFSHeap.base n .localBasis
  workspace : s.naturals (mainN 16)=BFSHeap.base n .workspace
  entryCap : s.naturals (mainN 17)=n^3
  count : s.naturals (mainN 18)=(requestParameters n kd kp).N
  width : s.naturals (mainN 19)=(requestParameters n kd kp).mU
  terms : s.naturals (mainN 20)=(requestParameters n kd kp).J
  ell : s.naturals (mainN 21)=(requestParameters n kd kp).ell
  scratch : s.naturals (mainN 26)=BFSHeap.base n .scratch
  left : s.naturals (mainN 52)=BFSHeap.base n .left
  raw : s.naturals (mainN 53)=BFSHeap.base n .raw
  basis : s.naturals (mainN 54)=BFSHeap.base n .basis
  newBasis : s.naturals (mainN 55)=BFSHeap.base n .newBasis
  adjoint : s.naturals (mainN 56)=BFSHeap.base n .adjoint
  level : s.naturals (mainN 58)=0
  levels : s.naturals (mainN 59)=(requestParameters n kd kp).D
  realTwo : realValue (s.reals (mainR 4))=2
  realZero : realValue (s.reals (mainR 8))=0
  realOne : realValue (s.reals (mainR 9))=1
  upper : realValue (s.reals (mainR 10))=magnitudeR (requestParameters n kd kp)^100/4
  lower : realValue (s.reals (mainR 14))=-(magnitudeR (requestParameters n kd kp)^100/4)
  logTwo : realValue (s.reals (mainR 11))=samplerReducedLog (requestedPrecision n kd kp) (requestParameters n kd kp).J 2
  pi : realValue (s.reals (mainR 12))=samplerRoundedPi (requestedPrecision n kd kp) (requestParameters n kd kp).J

theorem main_subdivision_setup_inputs (s : MachineState mainProgram)
    (n kd kp : ℕ) (hv : Valid n kd kp) (ctx : MainScheduleContext s n kd kp)
    (heap : ∀j : Fin 17,s.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n)
    (entries : s.naturals (cacheN 600)=n*n) (entryCap : s.naturals (cacheN 700)=n^3)
    (upper : realValue (s.reals (cacheR 2))=magnitudeR (requestParameters n kd kp)^100/4)
    (lower : realValue (s.reals (cacheR 3))=-(magnitudeR (requestParameters n kd kp)^100/4))
    (logTwo : realValue (s.reals (cacheR 4))=samplerReducedLog (requestedPrecision n kd kp) (requestParameters n kd kp).J 2)
    (pi : realValue (s.reals (cacheR 5))=samplerRoundedPi (requestedPrecision n kd kp) (requestParameters n kd kp).J) :
    MainSubdivisionInputs (subdivisionSetup s (requestedPrecision n kd kp)) n kd kp := by
  have hn : s.naturals (cacheTable 0)=n:=(ctx.values 0).trans (scheduleValue_order n kd kp hv)
  have hN : s.naturals (cacheTable 200)=(requestParameters n kd kp).N:=
    (ctx.values 200).trans (scheduleValue_newton n kd kp hv)
  have hw : s.naturals (cacheTable 180)=(requestParameters n kd kp).mU:=
    (ctx.values 180).trans (scheduleValue_word n kd kp hv)
  have hJ : s.naturals (cacheTable 190)=(requestParameters n kd kp).J:=
    (ctx.values 190).trans (scheduleValue_series n kd kp hv)
  have he : s.naturals (cacheTable 18)=(requestParameters n kd kp).ell:=
    (ctx.values 18).trans (scheduleValue_ell n kd kp hv)
  have hD : s.naturals (cacheTable 81)=(requestParameters n kd kp).D:=
    (ctx.values 81).trans (scheduleValue_rounds n kd kp hv)
  have c16 : s.naturals (cacheN 16)=n:=hn
  have c216 : s.naturals (cacheN 216)=(requestParameters n kd kp).N:=hN
  have c196 : s.naturals (cacheN 196)=(requestParameters n kd kp).mU:=hw
  have c206 : s.naturals (cacheN 206)=(requestParameters n kd kp).J:=hJ
  have c34 : s.naturals (cacheN 34)=(requestParameters n kd kp).ell:=he
  have c97 : s.naturals (cacheN 97)=(requestParameters n kd kp).D:=hD
  have heap2 : s.naturals (cacheN 514)=2*BFSHeap.stride n:=heap 2
  have heap4 : s.naturals (cacheN 516)=4*BFSHeap.stride n:=heap 4
  have heap13 : s.naturals (cacheN 525)=13*BFSHeap.stride n:=heap 13
  have heap14 : s.naturals (cacheN 526)=14*BFSHeap.stride n:=heap 14
  have heap12 : s.naturals (cacheN 524)=12*BFSHeap.stride n:=heap 12
  have heap9 : s.naturals (cacheN 521)=9*BFSHeap.stride n:=heap 9
  have heap10 : s.naturals (cacheN 522)=10*BFSHeap.stride n:=heap 10
  have heap11 : s.naturals (cacheN 523)=11*BFSHeap.stride n:=heap 11
  have heap15 : s.naturals (cacheN 527)=15*BFSHeap.stride n:=heap 15
  have heap6 : s.naturals (cacheN 518)=6*BFSHeap.stride n:=heap 6
  have heap7 : s.naturals (cacheN 519)=7*BFSHeap.stride n:=heap 7
  have heap3 : s.naturals (cacheN 515)=3*BFSHeap.stride n:=heap 3
  have heap8 : s.naturals (cacheN 520)=8*BFSHeap.stride n:=heap 8
  have heap5 : s.naturals (cacheN 517)=5*BFSHeap.stride n:=heap 5
  have d2_4 : cacheR 2≠mainR 4:=cacheR_ne_mainR 2 4
  have d2_8 : cacheR 2≠mainR 8:=cacheR_ne_mainR 2 8
  have d2_9 : cacheR 2≠mainR 9:=cacheR_ne_mainR 2 9
  have d2_10 : cacheR 2≠mainR 10:=cacheR_ne_mainR 2 10
  have d2_11 : cacheR 2≠mainR 11:=cacheR_ne_mainR 2 11
  have d2_12 : cacheR 2≠mainR 12:=cacheR_ne_mainR 2 12
  have d2_14 : cacheR 2≠mainR 14:=cacheR_ne_mainR 2 14
  have d3_4 : cacheR 3≠mainR 4:=cacheR_ne_mainR 3 4
  have d3_8 : cacheR 3≠mainR 8:=cacheR_ne_mainR 3 8
  have d3_9 : cacheR 3≠mainR 9:=cacheR_ne_mainR 3 9
  have d3_10 : cacheR 3≠mainR 10:=cacheR_ne_mainR 3 10
  have d3_11 : cacheR 3≠mainR 11:=cacheR_ne_mainR 3 11
  have d3_12 : cacheR 3≠mainR 12:=cacheR_ne_mainR 3 12
  have d3_14 : cacheR 3≠mainR 14:=cacheR_ne_mainR 3 14
  have d4_4 : cacheR 4≠mainR 4:=cacheR_ne_mainR 4 4
  have d4_8 : cacheR 4≠mainR 8:=cacheR_ne_mainR 4 8
  have d4_9 : cacheR 4≠mainR 9:=cacheR_ne_mainR 4 9
  have d4_10 : cacheR 4≠mainR 10:=cacheR_ne_mainR 4 10
  have d4_11 : cacheR 4≠mainR 11:=cacheR_ne_mainR 4 11
  have d4_12 : cacheR 4≠mainR 12:=cacheR_ne_mainR 4 12
  have d4_14 : cacheR 4≠mainR 14:=cacheR_ne_mainR 4 14
  have d5_4 : cacheR 5≠mainR 4:=cacheR_ne_mainR 5 4
  have d5_8 : cacheR 5≠mainR 8:=cacheR_ne_mainR 5 8
  have d5_9 : cacheR 5≠mainR 9:=cacheR_ne_mainR 5 9
  have d5_10 : cacheR 5≠mainR 10:=cacheR_ne_mainR 5 10
  have d5_11 : cacheR 5≠mainR 11:=cacheR_ne_mainR 5 11
  have d5_12 : cacheR 5≠mainR 12:=cacheR_ne_mainR 5 12
  have d5_14 : cacheR 5≠mainR 14:=cacheR_ne_mainR 5 14
  have two : realValue (roundBits (requestedPrecision n kd kp) 2)=2:=by
    simpa using roundBits_exact_powerTwo _ (requestedPrecision_ge_two n kd kp) 1
  have one : realValue (roundBits (requestedPrecision n kd kp) 1)=1:=by
    simpa using roundBits_exact_powerTwo _ (requestedPrecision_ge_two n kd kp) 0
  have zero : realValue (roundBits (requestedPrecision n kd kp) 0)=0:=by
    simp [roundBits,realValue,floatZero]
  refine ⟨subdivision_setup_context s _ n kd kp ctx,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [subdivisionSetup,subdivisionSetupOp720,subdivisionSetupOp721,subdivisionSetupOp722,subdivisionSetupOp723,subdivisionSetupOp724,subdivisionSetupOp725,subdivisionSetupOp726,subdivisionSetupOp727,subdivisionSetupOp728,subdivisionSetupOp729,subdivisionSetupOp730,subdivisionSetupOp731,subdivisionSetupOp732,subdivisionSetupOp733,subdivisionSetupOp734,subdivisionSetupOp735,subdivisionSetupOp736,subdivisionSetupOp737,subdivisionSetupOp738,subdivisionSetupOp739,subdivisionSetupOp740,subdivisionSetupOp741,subdivisionSetupOp742,subdivisionSetupOp743,subdivisionSetupOp744,subdivisionSetupOp745,subdivisionSetupOp746,subdivisionSetupOp747,subdivisionSetupOp748,subdivisionSetupOp749,subdivisionSetupOp750,subdivisionSetupOp751,subdivisionSetupOp752,naturalOperation,Function.update_apply,
    cacheTable,heapBaseRegister,cacheN_ne_mainN,mainN_ne_cacheN,
    mainN_injective.eq_iff,mainR_injective.eq_iff,cacheR_ne_mainR,mainR_ne_cacheR,
    ctx.zero,ctx.one,hn,hN,hw,hJ,he,hD,heap,entries,entryCap,
    upper,lower,logTwo,pi,two,one,zero,BFSHeap.base,BFSHeap.slot,
    c16,c216,c196,c206,c34,c97,heap2,heap4,heap13,heap14,heap12,heap9,heap10,heap11,heap15,heap6,heap7,heap3,heap8,heap5,
    d2_4,d2_8,d2_9,d2_10,d2_11,d2_12,d2_14,d3_4,d3_8,d3_9,d3_10,d3_11,d3_12,d3_14,d4_4,d4_8,d4_9,d4_10,d4_11,d4_12,d4_14,d5_4,d5_8,d5_9,d5_10,d5_11,d5_12,d5_14]
  all_goals rfl

end SchurFormal.MainVM

