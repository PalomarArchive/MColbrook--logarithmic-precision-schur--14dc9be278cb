module
public import Schur.MainGammaSteps
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

@[expose] noncomputable def gridStart (s:MachineState mainProgram):MachineState mainProgram:=
  let nn:=Function.update s.naturals (mainN 3) (s.naturals (cacheTable 80)+s.naturals (cacheN 0))
  {s with pc:=mainEntry 2,naturals:=nn}

theorem grid_start_step {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 453) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=gridStart s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_453,gridStart,naturalOperation]

theorem grid_start_context (s:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (gridStart s) n kd kp:=
  main_schedule_context_low_update s n kd kp h 3 (by decide) _ _

theorem grid_start_width (s:MachineState mainProgram) (n kd kp:ℕ)
    (hv:Valid n kd kp) (h:MainScheduleContext s n kd kp):
    (gridStart s).naturals (mainN 3)=(requestParameters n kd kp).H:=by
  simp only [gridStart,Function.update_self,h.values,h.zero,Nat.add_zero,scheduleValue_depth n kd kp hv]

theorem main_literal_two:((mainProgram.constants (mainLiteral 2):ℚ):ℝ)=2:=by
  rw [main_literal_constants]
  exact SamplerEntryVM.prep_real_constant_2

theorem main_literal_four:((mainProgram.constants (mainLiteral 3):ℚ):ℝ)=4:=by
  rw [main_literal_constants]
  exact SamplerEntryVM.prep_real_constant_3

theorem grid_return_code:mainProgram.code (mainEmbedding_2.labels 7)=.jump (mainPC 456):=by
  exact main_return_code_2

@[expose] noncomputable def gridFinish (s:MachineState mainProgram) (b width:ℕ):MachineState mainProgram:=
  let den:=roundBits b ((2^width:ℕ):ℝ)
  let four:=roundBits b 4
  let two:=roundBits b 2
  let eight:=roundBits b (realValue four*realValue two)
  let a:=Function.update s.reals (mainR 1) den
  let c:=Function.update a (mainR 0) four
  let d:=Function.update c (mainR 2) two
  let e:=Function.update d (mainR 0) eight
  let f:=Function.update e (cacheR 1) (roundBits b (realValue eight/realValue den))
  {s with pc:=mainPC 461,reals:=f}

theorem grid_finish_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b width:ℕ) (hb:2≤b)
    (hpc:s.pc=mainEmbedding_2.labels 7) (hs:s.status=.running) (hp:s.precision=some b)
    (hpower:s.naturals (mainN 5)=2^width):
    runFrom mainProgram A tape s 6=gridFinish s b width:=by
  have code:mainProgram.code s.pc=.jump (mainPC 456):=by rw [hpc,grid_return_code]
  have den:realValue (roundBits b ((2^width:ℕ):ℝ))=(2:ℝ)^width:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,zpow_natCast] using roundBits_exact_powerTwo b hb (width:ℤ)
  have den0:realValue (roundBits b ((2^width:ℕ):ℝ))≠0:=by rw [den];positivity
  have den0R:realValue (roundBits b ((2:ℝ)^width))≠0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using den0
  apply main_state_ext
  all_goals simp [runFrom,transition,code,hs,hp,main_code_456,main_code_457,main_code_458,
    main_code_459,main_code_460,hpower,main_literal_two,main_literal_four,
    mainR_injective.eq_iff,cacheR_ne_mainR,mainR_ne_cacheR,
    gridFinish,realOperation,den0,den0R,Function.update_apply]

theorem grid_finish_value (s:MachineState mainProgram) (b width:ℕ) (hb:2≤b):
    realValue ((gridFinish s b width).reals (cacheR 1))=8/(2:ℝ)^width:=by
  have two:realValue (roundBits b 2)=2:=by simpa using roundBits_exact_powerTwo b hb 1
  have four:realValue (roundBits b 4)=4:=by convert roundBits_exact_powerTwo b hb 2 using 1 <;> norm_num
  have eight:realValue (roundBits b 8)=8:=by convert roundBits_exact_powerTwo b hb 3 using 1 <;> norm_num
  have den:realValue (roundBits b ((2^width:ℕ):ℝ))=(2:ℝ)^width:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,zpow_natCast] using roundBits_exact_powerTwo b hb (width:ℤ)
  simp only [gridFinish,Function.update_self,four,two,show (4:ℝ)*2=8 by norm_num,eight,den]
  have hp:(2:ℝ)^(3-(width:ℤ))=8/(2:ℝ)^width:=by rw [zpow_sub₀ (by norm_num),zpow_natCast];norm_num
  rw [← hp]
  exact roundBits_exact_powerTwo b hb _

theorem grid_finish_context (s:MachineState mainProgram) (b width n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (gridFinish s b width) n kd kp:=
  ⟨h.status,h.precision,h.values,h.zero,h.one,h.two,h.four,h.eight⟩

end SchurFormal.MainVM
