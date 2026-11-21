module
public import Schur.RootInitializationProgram
public section
namespace SchurFormal.RootInitializationVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
theorem root_code_0:rootProgram.code 0=.natural 40 0 1:=by
  rw [root_control_code 0 (by unfold RootControl;omega)];rfl
theorem root_code_1:rootProgram.code 1=.natural 41 1 2:=by
  rw [root_control_code 1 (by unfold RootControl;omega)];rfl
theorem root_code_2:rootProgram.code 2=.natural 42 2 3:=by
  rw [root_control_code 2 (by unfold RootControl;omega)];rfl
theorem root_code_3:rootProgram.code 3=.literal 0 1 4:=by
  rw [root_control_code 3 (by unfold RootControl;omega)];rfl
theorem root_code_4:rootProgram.code 4=.naturalArithmetic .add 3 32 40 5:=by
  rw [root_control_code 4 (by unfold RootControl;omega)];rfl
theorem root_code_5:rootProgram.code 5=.naturalArithmetic .add 4 33 40 6:=by
  rw [root_control_code 5 (by unfold RootControl;omega)];rfl
theorem root_code_6:rootProgram.code 6=.naturalArithmetic .add 44 32 41 7:=by
  rw [root_control_code 6 (by unfold RootControl;omega)];rfl
theorem root_code_7:rootProgram.code 7=.naturalArithmetic .mul 5 44 42 40:=by
  rw [root_control_code 7 (by unfold RootControl;omega)];rfl
theorem root_code_10:rootProgram.code 10=.naturalArithmetic .add 45 34 40 11:=by
  rw [root_control_code 10 (by unfold RootControl;omega)];rfl
theorem root_code_11:rootProgram.code 11=.store 45 0 12:=by
  rw [root_control_code 11 (by unfold RootControl;omega)];rfl
theorem root_code_12:rootProgram.code 12=.literal 1 2 13:=by
  rw [root_control_code 12 (by unfold RootControl;omega)];rfl
theorem root_code_13:rootProgram.code 13=.arithmetic .sub 2 4 1 14:=by
  rw [root_control_code 13 (by unfold RootControl;omega)];rfl
theorem root_code_14:rootProgram.code 14=.naturalArithmetic .add 45 35 40 15:=by
  rw [root_control_code 14 (by unfold RootControl;omega)];rfl
theorem root_code_15:rootProgram.code 15=.store 45 2 16:=by
  rw [root_control_code 15 (by unfold RootControl;omega)];rfl
theorem root_code_16:rootProgram.code 16=.naturalArithmetic .add 45 45 41 17:=by
  rw [root_control_code 16 (by unfold RootControl;omega)];rfl
theorem root_code_17:rootProgram.code 17=.arithmetic .add 2 4 1 18:=by
  rw [root_control_code 17 (by unfold RootControl;omega)];rfl
theorem root_code_18:rootProgram.code 18=.store 45 2 19:=by
  rw [root_control_code 18 (by unfold RootControl;omega)];rfl
theorem root_code_19:rootProgram.code 19=.naturalArithmetic .add 45 45 41 20:=by
  rw [root_control_code 19 (by unfold RootControl;omega)];rfl
theorem root_code_20:rootProgram.code 20=.arithmetic .sub 2 5 1 21:=by
  rw [root_control_code 20 (by unfold RootControl;omega)];rfl
theorem root_code_21:rootProgram.code 21=.store 45 2 22:=by
  rw [root_control_code 21 (by unfold RootControl;omega)];rfl
theorem root_code_22:rootProgram.code 22=.naturalArithmetic .add 45 45 41 23:=by
  rw [root_control_code 22 (by unfold RootControl;omega)];rfl
theorem root_code_23:rootProgram.code 23=.arithmetic .add 2 5 1 24:=by
  rw [root_control_code 23 (by unfold RootControl;omega)];rfl
theorem root_code_24:rootProgram.code 24=.store 45 2 25:=by
  rw [root_control_code 24 (by unfold RootControl;omega)];rfl
theorem root_code_25:rootProgram.code 25=.jump 99:=by
  rw [root_control_code 25 (by unfold RootControl;omega)];rfl
end SchurFormal.RootInitializationVM
