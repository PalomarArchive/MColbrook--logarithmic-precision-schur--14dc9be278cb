module
public import Schur.MainFormationSetup
public import Schur.BFSHeapLayout
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

structure MainFormationInputs (s:MachineState mainProgram) (n kd kp:ℕ):Prop where
  context:MainScheduleContext s n kd kp
  pc:s.pc=mainEmbedding_6.labels 0
  order:s.naturals (mainN 128)=n
  input:s.naturals (mainN 129)=BFSHeap.base n .input
  sample:s.naturals (mainN 130)=BFSHeap.base n .compact
  scaled:s.naturals (mainN 131)=BFSHeap.base n .raw
  output:s.naturals (mainN 132)=BFSHeap.base n .schur
  width:s.naturals (mainN 133)=(requestParameters n kd kp).mU
  terms:s.naturals (mainN 134)=(requestParameters n kd kp).J
  endpoint:s.naturals (mainN 135)=(requestParameters n kd kp).ell
  cap:s.naturals (mainN 136)=n^3
  gamma:realValue (s.reals (mainR 32))=(requestParameters n kd kp).gamma
  logTwo:realValue (s.reals (mainR 33))=samplerReducedLog (requestedPrecision n kd kp) (requestParameters n kd kp).J 2
  pi:realValue (s.reals (mainR 34))=samplerRoundedPi (requestedPrecision n kd kp) (requestParameters n kd kp).J

theorem formation_setup_context (s:MachineState mainProgram) (b n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (formationSetup s b) n kd kp:=by
  have a0:MainScheduleContext (formationSetupOp550 s b) n kd kp:=
    main_schedule_context_low_update s n kd kp h 128 (by decide) (naturalOperation .add (s.naturals (cacheTable 0)) (s.naturals (cacheN 0))) (mainPC 551)
  have a1:MainScheduleContext (formationSetupOp551 (formationSetupOp550 s b) b) n kd kp:=
    main_schedule_context_low_update (formationSetupOp550 s b) n kd kp a0 129 (by decide) (naturalOperation .add ((formationSetupOp550 s b).naturals (heapBaseRegister 1)) ((formationSetupOp550 s b).naturals (cacheN 0))) (mainPC 552)
  have a2:MainScheduleContext (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) n kd kp:=
    main_schedule_context_low_update (formationSetupOp551 (formationSetupOp550 s b) b) n kd kp a1 130 (by decide) (naturalOperation .add ((formationSetupOp551 (formationSetupOp550 s b) b).naturals (heapBaseRegister 9)) ((formationSetupOp551 (formationSetupOp550 s b) b).naturals (cacheN 0))) (mainPC 553)
  have a3:MainScheduleContext (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) n kd kp:=
    main_schedule_context_low_update (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) n kd kp a2 131 (by decide) (naturalOperation .add ((formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b).naturals (heapBaseRegister 7)) ((formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b).naturals (cacheN 0))) (mainPC 554)
  have a4:MainScheduleContext (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) n kd kp:=
    main_schedule_context_low_update (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) n kd kp a3 132 (by decide) (naturalOperation .add ((formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b).naturals (heapBaseRegister 2)) ((formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b).naturals (cacheN 0))) (mainPC 555)
  have a5:MainScheduleContext (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) n kd kp:=
    main_schedule_context_low_update (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) n kd kp a4 133 (by decide) (naturalOperation .add ((formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b).naturals (cacheTable 180)) ((formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b).naturals (cacheN 0))) (mainPC 556)
  have a6:MainScheduleContext (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) n kd kp:=
    main_schedule_context_low_update (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) n kd kp a5 134 (by decide) (naturalOperation .add ((formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b).naturals (cacheTable 190)) ((formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b).naturals (cacheN 0))) (mainPC 557)
  have a7:MainScheduleContext (formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b) n kd kp:=
    main_schedule_context_low_update (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) n kd kp a6 135 (by decide) (naturalOperation .add ((formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b).naturals (cacheTable 18)) ((formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b).naturals (cacheN 0))) (mainPC 558)
  have a8:MainScheduleContext (formationSetupOp558 (formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b) b) n kd kp:=
    main_schedule_context_low_update (formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b) n kd kp a7 136 (by decide) (naturalOperation .add ((formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b).naturals (cacheN 700)) ((formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b).naturals (cacheN 0))) (mainPC 559)
  exact ⟨a8.status,a8.precision,a8.values,a8.zero,a8.one,a8.two,a8.four,a8.eight⟩

theorem main_formation_setup_inputs (s:MachineState mainProgram) (n kd kp:ℕ)
    (hv:Valid n kd kp) (h:MainScheduleContext s n kd kp)
    (hHeap:∀j:Fin 17,s.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n)
    (hCap:s.naturals (cacheN 700)=n^3)
    (hGamma:realValue (s.reals (cacheR 0))=(requestParameters n kd kp).gamma)
    (hLog:realValue (s.reals (cacheR 4))=samplerReducedLog (requestedPrecision n kd kp) (requestParameters n kd kp).J 2)
    (hPi:realValue (s.reals (cacheR 5))=samplerRoundedPi (requestedPrecision n kd kp) (requestParameters n kd kp).J):
    MainFormationInputs (formationSetup s (requestedPrecision n kd kp)) n kd kp:=by
  have hn:s.naturals (cacheTable 0)=n:=(h.values 0).trans (scheduleValue_order n kd kp hv)
  have hw:s.naturals (cacheTable 180)=(requestParameters n kd kp).mU:=
    (h.values 180).trans (scheduleValue_word n kd kp hv)
  have hJ:s.naturals (cacheTable 190)=(requestParameters n kd kp).J:=
    (h.values 190).trans (scheduleValue_series n kd kp hv)
  have hell:s.naturals (cacheTable 18)=(requestParameters n kd kp).ell:=
    (h.values 18).trans (scheduleValue_ell n kd kp hv)
  have hnOut128_0:(cacheTable 0)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut128_1:(heapBaseRegister 1)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut128_2:(heapBaseRegister 9)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut128_3:(heapBaseRegister 7)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut128_4:(heapBaseRegister 2)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut128_5:(cacheTable 180)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut128_6:(cacheTable 190)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut128_7:(cacheTable 18)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut128_8:(cacheN 700)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut128_9:(cacheN 0)≠mainN 128:=cacheN_ne_mainN _ _
  have hnOut129_0:(cacheTable 0)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut129_1:(heapBaseRegister 1)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut129_2:(heapBaseRegister 9)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut129_3:(heapBaseRegister 7)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut129_4:(heapBaseRegister 2)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut129_5:(cacheTable 180)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut129_6:(cacheTable 190)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut129_7:(cacheTable 18)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut129_8:(cacheN 700)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut129_9:(cacheN 0)≠mainN 129:=cacheN_ne_mainN _ _
  have hnOut130_0:(cacheTable 0)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut130_1:(heapBaseRegister 1)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut130_2:(heapBaseRegister 9)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut130_3:(heapBaseRegister 7)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut130_4:(heapBaseRegister 2)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut130_5:(cacheTable 180)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut130_6:(cacheTable 190)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut130_7:(cacheTable 18)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut130_8:(cacheN 700)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut130_9:(cacheN 0)≠mainN 130:=cacheN_ne_mainN _ _
  have hnOut131_0:(cacheTable 0)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut131_1:(heapBaseRegister 1)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut131_2:(heapBaseRegister 9)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut131_3:(heapBaseRegister 7)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut131_4:(heapBaseRegister 2)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut131_5:(cacheTable 180)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut131_6:(cacheTable 190)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut131_7:(cacheTable 18)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut131_8:(cacheN 700)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut131_9:(cacheN 0)≠mainN 131:=cacheN_ne_mainN _ _
  have hnOut132_0:(cacheTable 0)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut132_1:(heapBaseRegister 1)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut132_2:(heapBaseRegister 9)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut132_3:(heapBaseRegister 7)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut132_4:(heapBaseRegister 2)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut132_5:(cacheTable 180)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut132_6:(cacheTable 190)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut132_7:(cacheTable 18)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut132_8:(cacheN 700)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut132_9:(cacheN 0)≠mainN 132:=cacheN_ne_mainN _ _
  have hnOut133_0:(cacheTable 0)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut133_1:(heapBaseRegister 1)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut133_2:(heapBaseRegister 9)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut133_3:(heapBaseRegister 7)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut133_4:(heapBaseRegister 2)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut133_5:(cacheTable 180)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut133_6:(cacheTable 190)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut133_7:(cacheTable 18)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut133_8:(cacheN 700)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut133_9:(cacheN 0)≠mainN 133:=cacheN_ne_mainN _ _
  have hnOut134_0:(cacheTable 0)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut134_1:(heapBaseRegister 1)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut134_2:(heapBaseRegister 9)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut134_3:(heapBaseRegister 7)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut134_4:(heapBaseRegister 2)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut134_5:(cacheTable 180)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut134_6:(cacheTable 190)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut134_7:(cacheTable 18)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut134_8:(cacheN 700)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut134_9:(cacheN 0)≠mainN 134:=cacheN_ne_mainN _ _
  have hnOut135_0:(cacheTable 0)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut135_1:(heapBaseRegister 1)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut135_2:(heapBaseRegister 9)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut135_3:(heapBaseRegister 7)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut135_4:(heapBaseRegister 2)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut135_5:(cacheTable 180)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut135_6:(cacheTable 190)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut135_7:(cacheTable 18)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut135_8:(cacheN 700)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut135_9:(cacheN 0)≠mainN 135:=cacheN_ne_mainN _ _
  have hnOut136_0:(cacheTable 0)≠mainN 136:=cacheN_ne_mainN _ _
  have hnOut136_1:(heapBaseRegister 1)≠mainN 136:=cacheN_ne_mainN _ _
  have hnOut136_2:(heapBaseRegister 9)≠mainN 136:=cacheN_ne_mainN _ _
  have hnOut136_3:(heapBaseRegister 7)≠mainN 136:=cacheN_ne_mainN _ _
  have hnOut136_4:(heapBaseRegister 2)≠mainN 136:=cacheN_ne_mainN _ _
  have hnOut136_5:(cacheTable 180)≠mainN 136:=cacheN_ne_mainN _ _
  have hnOut136_6:(cacheTable 190)≠mainN 136:=cacheN_ne_mainN _ _
  have hnOut136_7:(cacheTable 18)≠mainN 136:=cacheN_ne_mainN _ _
  have hnOut136_8:(cacheN 700)≠mainN 136:=cacheN_ne_mainN _ _
  have hnOut136_9:(cacheN 0)≠mainN 136:=cacheN_ne_mainN _ _
  have hrOut32_0:cacheR 0≠mainR 32:=cacheR_ne_mainR _ _
  have hrOut32_4:cacheR 4≠mainR 32:=cacheR_ne_mainR _ _
  have hrOut32_5:cacheR 5≠mainR 32:=cacheR_ne_mainR _ _
  have hrOut33_0:cacheR 0≠mainR 33:=cacheR_ne_mainR _ _
  have hrOut33_4:cacheR 4≠mainR 33:=cacheR_ne_mainR _ _
  have hrOut33_5:cacheR 5≠mainR 33:=cacheR_ne_mainR _ _
  have hrOut34_0:cacheR 0≠mainR 34:=cacheR_ne_mainR _ _
  have hrOut34_4:cacheR 4≠mainR 34:=cacheR_ne_mainR _ _
  have hrOut34_5:cacheR 5≠mainR 34:=cacheR_ne_mainR _ _
  refine ⟨formation_setup_context s _ n kd kp h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply Fin.ext
    change familyLabelStart mainSources 6=familyLabelStart mainSources 6+0
    omega
  all_goals simp [formationSetup,formationSetupOp550,formationSetupOp551,formationSetupOp552,
    formationSetupOp553,formationSetupOp554,formationSetupOp555,formationSetupOp556,
    formationSetupOp557,formationSetupOp558,formationSetupOp559,formationSetupOp560,
    formationSetupOp561,naturalOperation,h.zero,hn,hw,hJ,hell,hCap,hGamma,hLog,hPi,
    mainN_injective.eq_iff,mainR_injective.eq_iff,cacheN_ne_mainN,cacheR_ne_mainR,mainR_ne_cacheR,
    Function.update_apply,hnOut128_0,hnOut128_1,hnOut128_2,hnOut128_3,hnOut128_4,hnOut128_5,hnOut128_6,hnOut128_7,hnOut128_8,hnOut128_9,hnOut129_0,hnOut129_1,hnOut129_2,hnOut129_3,hnOut129_4,hnOut129_5,hnOut129_6,hnOut129_7,hnOut129_8,hnOut129_9,hnOut130_0,hnOut130_1,hnOut130_2,hnOut130_3,hnOut130_4,hnOut130_5,hnOut130_6,hnOut130_7,hnOut130_8,hnOut130_9,hnOut131_0,hnOut131_1,hnOut131_2,hnOut131_3,hnOut131_4,hnOut131_5,hnOut131_6,hnOut131_7,hnOut131_8,hnOut131_9,hnOut132_0,hnOut132_1,hnOut132_2,hnOut132_3,hnOut132_4,hnOut132_5,hnOut132_6,hnOut132_7,hnOut132_8,hnOut132_9,hnOut133_0,hnOut133_1,hnOut133_2,hnOut133_3,hnOut133_4,hnOut133_5,hnOut133_6,hnOut133_7,hnOut133_8,hnOut133_9,hnOut134_0,hnOut134_1,hnOut134_2,hnOut134_3,hnOut134_4,hnOut134_5,hnOut134_6,hnOut134_7,hnOut134_8,hnOut134_9,hnOut135_0,hnOut135_1,hnOut135_2,hnOut135_3,hnOut135_4,hnOut135_5,hnOut135_6,hnOut135_7,hnOut135_8,hnOut135_9,hnOut136_0,hnOut136_1,hnOut136_2,hnOut136_3,hnOut136_4,hnOut136_5,hnOut136_6,hnOut136_7,hnOut136_8,hnOut136_9,hrOut32_0,hrOut32_4,hrOut32_5,hrOut33_0,hrOut33_4,hrOut33_5,hrOut34_0,hrOut34_4,hrOut34_5,hHeap,BFSHeap.base,BFSHeap.slot]

end SchurFormal.MainVM
