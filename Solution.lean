module
public import Schur.MainGuarantees

/-! The full requested-confidence theorem for one fixed finite program.
The operational model and independently reviewed Challenge are unchanged. -/
public section
namespace SchurFormal

theorem main_result:MainTheorem:=
  encoded_main_guarantees_imply_main MainVM.mainProgram MainVM.mainWorkCap MainVM.mainWordCap
    MainProof.main_encoded_guarantees MainVM.main_word_cap_linear MainVM.main_work_cap_quadratic

#print axioms main_result

end SchurFormal
