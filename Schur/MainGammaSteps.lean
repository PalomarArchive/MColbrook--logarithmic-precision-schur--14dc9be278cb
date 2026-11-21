module
public import Schur.MainScheduleContext
public import Schur.MainRegisterFacts
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

@[expose] noncomputable def gammaStart (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheTable 1)+s.naturals (cacheTable 30)
  let nn:=Function.update s.naturals (mainN 3) value
  {s with pc:=mainEntry 1,naturals:=nn}

theorem gamma_start_step {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 448) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=gammaStart s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_448,gammaStart,naturalOperation]

theorem gamma_start_context (s:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (gammaStart s) n kd kp:=
  main_schedule_context_low_update s n kd kp h 3 (by decide) _ _

theorem gamma_start_width (s:MachineState mainProgram) (n kd kp:ℕ)
    (hv:Valid n kd kp) (h:MainScheduleContext s n kd kp):
    (gammaStart s).naturals (mainN 3)=gammaExponent n kd kp:=by
  simp only [gammaStart,Function.update_self,h.values,scheduleValue_deltaExponent n kd kp hv,gammaExponent]

theorem gamma_return_code:mainProgram.code (mainEmbedding_1.labels 7)=.jump (mainPC 450):=by
  exact main_return_code_1

theorem main_literal_one:((mainProgram.constants (mainLiteral 1):ℚ):ℝ)=1:=by
  rw [main_literal_constants]
  exact SamplerEntryVM.prep_real_constant_1

@[expose] noncomputable def gammaFinish (s:MachineState mainProgram) (b width:ℕ):MachineState mainProgram:=
  let den:=roundBits b ((2^width:ℕ):ℝ)
  let one:=roundBits b 1
  let a:=Function.update s.reals (mainR 1) den
  let c:=Function.update a (mainR 0) one
  let d:=Function.update c (cacheR 0) (roundBits b (realValue one/realValue den))
  {s with pc:=mainPC 453,reals:=d}

theorem gamma_finish_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b width:ℕ) (hb:2≤b)
    (hpc:s.pc=mainEmbedding_1.labels 7) (hs:s.status=.running) (hp:s.precision=some b)
    (hpower:s.naturals (mainN 5)=2^width):
    runFrom mainProgram A tape s 4=gammaFinish s b width:=by
  have code:mainProgram.code s.pc=.jump (mainPC 450):=by rw [hpc,gamma_return_code]
  have den:realValue (roundBits b ((2^width:ℕ):ℝ))=(2:ℝ)^width:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,zpow_natCast] using roundBits_exact_powerTwo b hb (width:ℤ)
  have den0:realValue (roundBits b ((2^width:ℕ):ℝ))≠0:=by rw [den];positivity
  have den0R:realValue (roundBits b ((2:ℝ)^width))≠0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using den0
  apply main_state_ext
  all_goals simp [runFrom,transition,code,hs,hp,main_code_450,main_code_451,main_code_452,
    hpower,main_literal_one,mainR_injective.eq_iff,cacheR_ne_mainR,mainR_ne_cacheR,
    gammaFinish,realOperation,den0,den0R,Function.update_apply]

theorem gamma_finish_value (s:MachineState mainProgram) (b width:ℕ) (hb:2≤b):
    realValue ((gammaFinish s b width).reals (cacheR 0))=1/(2:ℝ)^width:=by
  have one:realValue (roundBits b 1)=1:=by simpa using roundBits_exact_powerTwo b hb 0
  have den:realValue (roundBits b ((2^width:ℕ):ℝ))=(2:ℝ)^width:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,zpow_natCast] using roundBits_exact_powerTwo b hb (width:ℤ)
  simp only [gammaFinish,Function.update_self,one,den]
  simpa only [zpow_neg,zpow_natCast,one_div] using roundBits_exact_powerTwo b hb (-(width:ℤ))

theorem gamma_finish_context (s:MachineState mainProgram) (b width n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (gammaFinish s b width) n kd kp:=
  ⟨h.status,h.precision,h.values,h.zero,h.one,h.two,h.four,h.eight⟩

end SchurFormal.MainVM
