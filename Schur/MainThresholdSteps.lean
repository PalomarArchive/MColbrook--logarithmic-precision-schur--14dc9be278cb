module
public import Schur.MainGammaSteps
public import Schur.StoredSign
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

@[expose] noncomputable def thresholdExponent (n kd kp:ℕ):ℕ:=100*scheduleValue n kd kp 440-2

@[expose] noncomputable def thresholdStart (s:MachineState mainProgram):MachineState mainProgram:=
  let a:=Function.update s.naturals (cacheN 6) 100
  let c:=Function.update a (mainN 3) (s.naturals (cacheTable 440)*100-s.naturals (cacheN 2))
  {s with pc:=mainEntry 3,naturals:=c}

theorem threshold_start_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 461) (hs:s.status=.running):
    runFrom mainProgram A tape s 3=thresholdStart s:=by
  have h60:cacheN 6≠cacheTable 440:=by
    intro hh;have hv:=congrArg Fin.val hh
    rw [cacheTable_address] at hv
    change familyNaturalCount mainSources+512+6=familyNaturalCount mainSources+528+440 at hv
    omega
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_461,main_code_462,main_code_463,
    thresholdStart,naturalOperation,mainN_ne_cacheN,cacheN_ne_mainN,cacheN_injective.eq_iff,
    Function.update_apply,Ne.symm h60]

theorem threshold_start_context (s:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (thresholdStart s) n kd kp:=by
  have hc (j:Fin 441):cacheTable j≠cacheN 6:=by
    intro he;have hv:=congrArg Fin.val he
    rw [cacheTable_address] at hv
    change familyNaturalCount mainSources+528+j.val=familyNaturalCount mainSources+512+6 at hv
    omega
  constructor
  · exact h.status
  · exact h.precision
  · intro j
    have hn:cacheTable j≠mainN 3:=cacheN_ne_mainN _ _
    simpa [thresholdStart,Function.update_apply,hc j,hn] using h.values j
  all_goals simpa [thresholdStart,Function.update_apply,cacheN_ne_mainN,
    cacheN_injective.eq_iff] using (by first | exact h.zero | exact h.one | exact h.two | exact h.four | exact h.eight)

theorem threshold_start_width (s:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):
    (thresholdStart s).naturals (mainN 3)=thresholdExponent n kd kp:=by
  simp only [thresholdStart,Function.update_self,h.values,h.two,thresholdExponent]
  rw [Nat.mul_comm]

theorem threshold_return_code:mainProgram.code (mainEmbedding_3.labels 7)=.jump (mainPC 464):=by
  exact main_return_code_3

theorem main_literal_zero:((mainProgram.constants (mainLiteral 0):ℚ):ℝ)=0:=by
  rw [main_literal_constants]
  exact SamplerEntryVM.prep_real_constant_0

@[expose] noncomputable def thresholdFinish (s:MachineState mainProgram) (b width:ℕ):MachineState mainProgram:=
  let positive:=roundBits b ((2^width:ℕ):ℝ)
  let zero:=roundBits b 0
  let negative:=roundBits b (realValue zero-realValue positive)
  let a:=Function.update s.reals (cacheR 2) positive
  let c:=Function.update a (mainR 0) zero
  let d:=Function.update c (cacheR 3) negative
  {s with pc:=mainPC 467,reals:=d}

theorem threshold_finish_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b width:ℕ)
    (hpc:s.pc=mainEmbedding_3.labels 7) (hs:s.status=.running) (hp:s.precision=some b)
    (hpower:s.naturals (mainN 5)=2^width):
    runFrom mainProgram A tape s 4=thresholdFinish s b width:=by
  have code:mainProgram.code s.pc=.jump (mainPC 464):=by rw [hpc,threshold_return_code]
  have h0:mainR 0≠cacheR 2:=mainR_ne_cacheR 0 2
  have h02:cacheR 2≠mainR 0:=cacheR_ne_mainR 2 0
  have h03:cacheR 3≠mainR 0:=cacheR_ne_mainR 3 0
  apply main_state_ext
  all_goals simp [runFrom,transition,code,hs,hp,main_code_464,main_code_465,main_code_466,
    hpower,main_literal_zero,cacheR_injective.eq_iff,h0,h02,h03,
    thresholdFinish,realOperation,Function.update_apply]

theorem threshold_finish_positive (s:MachineState mainProgram) (b width:ℕ) (hb:2≤b):
    realValue ((thresholdFinish s b width).reals (cacheR 2))=(2:ℝ)^width:=by
  have h0:cacheR 2≠mainR 0:=cacheR_ne_mainR 2 0
  simp only [thresholdFinish,Function.update_apply,cacheR_injective.eq_iff,h0,show (2:Fin 128)≠3 by decide,ite_false,ite_true]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,zpow_natCast] using roundBits_exact_powerTwo b hb (width:ℤ)

theorem threshold_finish_negative (s:MachineState mainProgram) (b width:ℕ) (hb:2≤b):
    realValue ((thresholdFinish s b width).reals (cacheR 3))=-(2:ℝ)^width:=by
  have hz:realValue (roundBits b 0)=0:=by
    simp [roundBits,realValue,floatZero]
  simp only [thresholdFinish,Function.update_self,hz,zero_sub,roundBits_neg_rounded b hb]
  congr 1
  simpa only [Nat.cast_pow,Nat.cast_ofNat,zpow_natCast] using roundBits_exact_powerTwo b hb (width:ℤ)

theorem threshold_finish_context (s:MachineState mainProgram) (b width n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (thresholdFinish s b width) n kd kp:=
  ⟨h.status,h.precision,h.values,h.zero,h.one,h.two,h.four,h.eight⟩

end SchurFormal.MainVM
