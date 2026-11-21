module

public import Schur.OutputAssemblyControl

public section

namespace SchurFormal.OutputAssemblyVM

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

theorem output_code_0:outputProgram.code 0=.natural 40 0 1:=
  output_control_code 0 (by unfold OutputControl;omega)

theorem output_code_1:outputProgram.code 1=.natural 41 1 2:=
  output_control_code 1 (by unfold OutputControl;omega)

theorem output_code_2:outputProgram.code 2=.natural 42 2 3:=
  output_control_code 2 (by unfold OutputControl;omega)

theorem output_code_3:outputProgram.code 3=.natural 43 4 4:=
  output_control_code 3 (by unfold OutputControl;omega)

theorem output_code_4:outputProgram.code 4=.naturalArithmetic .mul 44 32 32 5:=
  output_control_code 4 (by unfold OutputControl;omega)

theorem output_code_5:outputProgram.code 5=.naturalEqual 33 40 10 40:=
  output_control_code 5 (by unfold OutputControl;omega)

theorem output_code_10:outputProgram.code 10=.literal 0 0 11:=
  output_control_code 10 (by unfold OutputControl;omega)

theorem output_code_11:outputProgram.code 11=.naturalArithmetic .mul 3 44 43 12:=
  output_control_code 11 (by unfold OutputControl;omega)

theorem output_code_12:outputProgram.code 12=.naturalArithmetic .add 4 36 40 100:=
  output_control_code 12 (by unfold OutputControl;omega)

theorem output_code_20:outputProgram.code 20=.literal 0 1 21:=
  output_control_code 20 (by unfold OutputControl;omega)

theorem output_code_21:outputProgram.code 21=.naturalArithmetic .add 3 32 40 22:=
  output_control_code 21 (by unfold OutputControl;omega)

theorem output_code_22:outputProgram.code 22=.naturalArithmetic .add 4 36 40 23:=
  output_control_code 22 (by unfold OutputControl;omega)

theorem output_code_23:outputProgram.code 23=.naturalArithmetic .add 46 32 41 24:=
  output_control_code 23 (by unfold OutputControl;omega)

theorem output_code_24:outputProgram.code 24=.naturalArithmetic .mul 5 46 43 120:=
  output_control_code 24 (by unfold OutputControl;omega)

theorem output_code_40:outputProgram.code 40=.naturalArithmetic .add 3 44 40 41:=
  output_control_code 40 (by unfold OutputControl;omega)

theorem output_code_41:outputProgram.code 41=.naturalArithmetic .add 4 41 40 42:=
  output_control_code 41 (by unfold OutputControl;omega)

theorem output_code_42:outputProgram.code 42=.naturalArithmetic .add 5 34 40 43:=
  output_control_code 42 (by unfold OutputControl;omega)

theorem output_code_43:outputProgram.code 43=.naturalArithmetic .add 6 36 40 44:=
  output_control_code 43 (by unfold OutputControl;omega)

theorem output_code_44:outputProgram.code 44=.naturalArithmetic .add 7 41 40 45:=
  output_control_code 44 (by unfold OutputControl;omega)

theorem output_code_45:outputProgram.code 45=.naturalArithmetic .add 8 42 40 46:=
  output_control_code 45 (by unfold OutputControl;omega)

theorem output_code_46:outputProgram.code 46=.naturalArithmetic .add 9 40 40 47:=
  output_control_code 46 (by unfold OutputControl;omega)

theorem output_code_47:outputProgram.code 47=.naturalArithmetic .add 10 40 40 48:=
  output_control_code 47 (by unfold OutputControl;omega)

theorem output_code_48:outputProgram.code 48=.naturalArithmetic .add 11 40 40 49:=
  output_control_code 48 (by unfold OutputControl;omega)

theorem output_code_49:outputProgram.code 49=.naturalArithmetic .add 12 40 40 150:=
  output_control_code 49 (by unfold OutputControl;omega)

theorem output_code_50:outputProgram.code 50=.naturalArithmetic .add 3 44 40 51:=
  output_control_code 50 (by unfold OutputControl;omega)

theorem output_code_51:outputProgram.code 51=.naturalArithmetic .add 4 41 40 52:=
  output_control_code 51 (by unfold OutputControl;omega)

theorem output_code_52:outputProgram.code 52=.naturalArithmetic .add 5 35 40 53:=
  output_control_code 52 (by unfold OutputControl;omega)

theorem output_code_53:outputProgram.code 53=.naturalArithmetic .add 6 36 40 54:=
  output_control_code 53 (by unfold OutputControl;omega)

theorem output_code_54:outputProgram.code 54=.naturalArithmetic .add 7 41 40 55:=
  output_control_code 54 (by unfold OutputControl;omega)

theorem output_code_55:outputProgram.code 55=.naturalArithmetic .add 8 42 40 56:=
  output_control_code 55 (by unfold OutputControl;omega)

theorem output_code_56:outputProgram.code 56=.naturalArithmetic .add 9 40 40 57:=
  output_control_code 56 (by unfold OutputControl;omega)

theorem output_code_57:outputProgram.code 57=.naturalArithmetic .add 10 40 40 58:=
  output_control_code 57 (by unfold OutputControl;omega)

theorem output_code_58:outputProgram.code 58=.naturalArithmetic .add 11 40 40 59:=
  output_control_code 58 (by unfold OutputControl;omega)

theorem output_code_59:outputProgram.code 59=.naturalArithmetic .add 12 41 40 200:=
  output_control_code 59 (by unfold OutputControl;omega)
end SchurFormal.OutputAssemblyVM
