module
public import Schur.InitialFormationLinking
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem formation_state_ext {s t : MachineState formationProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by cases s;cases t;simp_all

@[expose] def FormationControl (pc : Fin 901) : Prop:=
  pc.val<100 ∨ (111≤pc.val ∧ pc.val<200) ∨ (650≤pc.val ∧ pc.val<700) ∨
    (719≤pc.val ∧ pc.val<750) ∨ (769≤pc.val ∧ pc.val<800) ∨ 819≤pc.val

private theorem formation_block_none (block : FiniteBlock formationShape) (start : ℕ)
    (pc : Fin 901) (labels : ∀i,(block.labels i).val=start+i.val)
    (outside : pc.val<start ∨ start+(block.source.extraLabels+1)≤pc.val) :
    blockCodeAt block pc=none := by
  apply blockCodeAt_none
  intro i hi
  have hv:=congrArg Fin.val hi
  rw [labels] at hv
  have hb:=i.isLt
  omega

theorem formation_control_code (pc : Fin 901) (h : FormationControl pc) :
    formationProgram.code pc=formationFallback pc := by
  have h0 : blockCodeAt formationInputBlock pc=none:=
    formation_block_none formationInputBlock 100 pc (fun _=>rfl) (by
      change pc.val<100 ∨ 111≤pc.val
      unfold FormationControl at h
      omega)
  have h1 : blockCodeAt formationSampleBlock pc=none:=
    formation_block_none formationSampleBlock 200 pc (fun _=>rfl) (by
      change pc.val<200 ∨ 650≤pc.val
      unfold FormationControl at h
      omega)
  have h2 : blockCodeAt formationDivideBlock pc=none:=
    formation_block_none formationDivideBlock 700 pc (fun _=>rfl) (by
      change pc.val<700 ∨ 719≤pc.val
      unfold FormationControl at h
      omega)
  have h3 : blockCodeAt formationScaleBlock pc=none:=
    formation_block_none formationScaleBlock 750 pc (fun _=>rfl) (by
      change pc.val<750 ∨ 769≤pc.val
      unfold FormationControl at h
      omega)
  have h4 : blockCodeAt formationAddBlock pc=none:=
    formation_block_none formationAddBlock 800 pc (fun _=>rfl) (by
      change pc.val<800 ∨ 819≤pc.val
      unfold FormationControl at h
      omega)
  change linkedCode formationFallback [formationInputBlock,formationSampleBlock,formationDivideBlock,formationScaleBlock,formationAddBlock] pc=_
  simp only [linkedCode,h0,h1,h2,h3,h4,Option.getD_none]

theorem formation_input_return_code : formationProgram.code 110=.jump 111:=
  linkedCode_return formationFallback [] [formationSampleBlock,formationDivideBlock,formationScaleBlock,formationAddBlock]
    formationInputBlock (formation_prefix_disjoint _ _ _ rfl)
theorem formation_sample_return_code : formationProgram.code 649=.jump 650:=
  linkedCode_return formationFallback [formationInputBlock] [formationDivideBlock,formationScaleBlock,formationAddBlock]
    formationSampleBlock (formation_prefix_disjoint _ _ _ rfl)
theorem formation_divide_return_code : formationProgram.code 718=.jump 719:=
  linkedCode_return formationFallback [formationInputBlock,formationSampleBlock] [formationScaleBlock,formationAddBlock]
    formationDivideBlock (formation_prefix_disjoint _ _ _ rfl)
theorem formation_scale_return_code : formationProgram.code 768=.jump 769:=
  linkedCode_return formationFallback [formationInputBlock,formationSampleBlock,formationDivideBlock] [formationAddBlock]
    formationScaleBlock (formation_prefix_disjoint _ _ _ rfl)
theorem formation_add_return_code : formationProgram.code 818=.jump 819:=
  linkedCode_return formationFallback [formationInputBlock,formationSampleBlock,formationDivideBlock,formationScaleBlock] []
    formationAddBlock (formation_prefix_disjoint _ _ _ rfl)

theorem formation_code_0 : formationProgram.code 0=.natural 140 0 1:=formation_control_code 0 (by unfold FormationControl;omega)
theorem formation_code_1 : formationProgram.code 1=.natural 141 1 2:=formation_control_code 1 (by unfold FormationControl;omega)
theorem formation_code_2 : formationProgram.code 2=.natural 142 2 3:=formation_control_code 2 (by unfold FormationControl;omega)
theorem formation_code_3 : formationProgram.code 3=.natural 143 0 4:=formation_control_code 3 (by unfold FormationControl;omega)
theorem formation_code_4 : formationProgram.code 4=.natural 137 0 5:=formation_control_code 4 (by unfold FormationControl;omega)
theorem formation_code_5 : formationProgram.code 5=.naturalArithmetic .mul 138 128 128 6:=formation_control_code 5 (by unfold FormationControl;omega)
theorem formation_code_6 : formationProgram.code 6=.naturalArithmetic .mul 139 138 142 7:=formation_control_code 6 (by unfold FormationControl;omega)
theorem formation_code_7 : formationProgram.code 7=.naturalArithmetic .add 3 139 140 8:=formation_control_code 7 (by unfold FormationControl;omega)
theorem formation_code_8 : formationProgram.code 8=.naturalArithmetic .add 4 129 140 100:=formation_control_code 8 (by unfold FormationControl;omega)
theorem formation_code_111 : formationProgram.code 111=.naturalArithmetic .add 3 133 140 112:=formation_control_code 111 (by unfold FormationControl;omega)
theorem formation_code_112 : formationProgram.code 112=.naturalArithmetic .add 4 134 140 113:=formation_control_code 112 (by unfold FormationControl;omega)
theorem formation_code_113 : formationProgram.code 113=.naturalArithmetic .add 5 135 140 114:=formation_control_code 113 (by unfold FormationControl;omega)
theorem formation_code_114 : formationProgram.code 114=.naturalArithmetic .add 6 138 140 115:=formation_control_code 114 (by unfold FormationControl;omega)
theorem formation_code_115 : formationProgram.code 115=.naturalArithmetic .add 7 130 140 116:=formation_control_code 115 (by unfold FormationControl;omega)
theorem formation_code_116 : formationProgram.code 116=.naturalArithmetic .add 8 137 140 117:=formation_control_code 116 (by unfold FormationControl;omega)
theorem formation_code_117 : formationProgram.code 117=.naturalArithmetic .add 9 136 140 118:=formation_control_code 117 (by unfold FormationControl;omega)
theorem formation_code_118 : formationProgram.code 118=.copy 13 33 119:=formation_control_code 118 (by unfold FormationControl;omega)
theorem formation_code_119 : formationProgram.code 119=.copy 22 34 200:=formation_control_code 119 (by unfold FormationControl;omega)
theorem formation_code_650 : formationProgram.code 650=.naturalArithmetic .add 137 8 140 651:=formation_control_code 650 (by unfold FormationControl;omega)
theorem formation_code_651 : formationProgram.code 651=.naturalLess 15 141 652 880:=formation_control_code 651 (by unfold FormationControl;omega)
theorem formation_code_652 : formationProgram.code 652=.castNatural 35 128 653:=formation_control_code 652 (by unfold FormationControl;omega)
theorem formation_code_653 : formationProgram.code 653=.squareRoot 35 35 654:=formation_control_code 653 (by unfold FormationControl;omega)
theorem formation_code_654 : formationProgram.code 654=.literal 0 0 655:=formation_control_code 654 (by unfold FormationControl;omega)
theorem formation_code_655 : formationProgram.code 655=.equal 35 0 880 656:=formation_control_code 655 (by unfold FormationControl;omega)
theorem formation_code_656 : formationProgram.code 656=.copy 1 35 657:=formation_control_code 656 (by unfold FormationControl;omega)
theorem formation_code_657 : formationProgram.code 657=.naturalArithmetic .add 3 139 140 658:=formation_control_code 657 (by unfold FormationControl;omega)
theorem formation_code_658 : formationProgram.code 658=.naturalArithmetic .add 4 130 140 659:=formation_control_code 658 (by unfold FormationControl;omega)
theorem formation_code_659 : formationProgram.code 659=.naturalArithmetic .add 5 140 140 660:=formation_control_code 659 (by unfold FormationControl;omega)
theorem formation_code_660 : formationProgram.code 660=.naturalArithmetic .add 6 131 140 700:=formation_control_code 660 (by unfold FormationControl;omega)
theorem formation_code_719 : formationProgram.code 719=.naturalLess 11 141 720 880:=formation_control_code 719 (by unfold FormationControl;omega)
theorem formation_code_720 : formationProgram.code 720=.copy 1 32 721:=formation_control_code 720 (by unfold FormationControl;omega)
theorem formation_code_721 : formationProgram.code 721=.naturalArithmetic .add 3 139 140 722:=formation_control_code 721 (by unfold FormationControl;omega)
theorem formation_code_722 : formationProgram.code 722=.naturalArithmetic .add 4 131 140 723:=formation_control_code 722 (by unfold FormationControl;omega)
theorem formation_code_723 : formationProgram.code 723=.naturalArithmetic .add 5 140 140 724:=formation_control_code 723 (by unfold FormationControl;omega)
theorem formation_code_724 : formationProgram.code 724=.naturalArithmetic .add 6 131 140 750:=formation_control_code 724 (by unfold FormationControl;omega)
theorem formation_code_769 : formationProgram.code 769=.naturalArithmetic .add 3 139 140 770:=formation_control_code 769 (by unfold FormationControl;omega)
theorem formation_code_770 : formationProgram.code 770=.naturalArithmetic .add 4 129 140 771:=formation_control_code 770 (by unfold FormationControl;omega)
theorem formation_code_771 : formationProgram.code 771=.naturalArithmetic .add 5 131 140 772:=formation_control_code 771 (by unfold FormationControl;omega)
theorem formation_code_772 : formationProgram.code 772=.naturalArithmetic .add 6 132 140 800:=formation_control_code 772 (by unfold FormationControl;omega)
theorem formation_code_819 : formationProgram.code 819=.jump 900:=formation_control_code 819 (by unfold FormationControl;omega)
theorem formation_code_880 : formationProgram.code 880=.natural 143 1 900:=formation_control_code 880 (by unfold FormationControl;omega)

theorem formation_code_900 : formationProgram.code 900=.halt 0:=formation_control_code 900 (by unfold FormationControl;omega)

end SchurFormal.InitialFormationVM
