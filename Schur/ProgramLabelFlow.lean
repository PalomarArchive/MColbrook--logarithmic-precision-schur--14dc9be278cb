module
public import Schur.ProgramEmbedding
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

@[expose] def InstructionLabelsSafe {R N L K:ℕ} (Safe:Fin L→Prop) :
    Instruction R N L K→Prop
  | .literal _ _ next=>Safe next
  | .copy _ _ next=>Safe next
  | .arithmetic _ _ _ _ next=>Safe next
  | .squareRoot _ _ next=>Safe next
  | .less _ _ yes no=>Safe yes ∧ Safe no
  | .equal _ _ yes no=>Safe yes ∧ Safe no
  | .natural _ _ next=>Safe next
  | .naturalArithmetic _ _ _ _ next=>Safe next
  | .naturalLess _ _ yes no=>Safe yes ∧ Safe no
  | .naturalEqual _ _ yes no=>Safe yes ∧ Safe no
  | .castNatural _ _ next=>Safe next
  | .selectPrecision _ next=>Safe next
  | .matrixInput _ _ next=>Safe next
  | .load _ _ next=>Safe next
  | .store _ _ next=>Safe next
  | .randomBit yes no=>Safe yes ∧ Safe no
  | .jump next=>Safe next
  | .halt _=>True

theorem transition_pc_safe {P:Program} {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState P)
    (Safe:Fin (P.extraLabels+1)→Prop) (hpc:Safe s.pc)
    (hcode:InstructionLabelsSafe Safe (P.code s.pc)) :
    Safe (transition P A tape s).pc := by
  by_cases hs:s.status=.running
  · generalize hc:P.code s.pc=instr at hcode
    cases instr <;> cases hp:s.precision <;> simp_all [transition,InstructionLabelsSafe]
    all_goals (try split_ifs) <;> simp_all
  · cases hstatus:s.status <;> simp_all [transition]

theorem renameInstruction_labels_safe {R N L K R' N' L' K':ℕ}
    (er:Fin R↪Fin R') (en:Fin N↪Fin N') (el:Fin L↪Fin L') (ek:Fin K↪Fin K')
    (Safe:Fin L'→Prop) (h:∀label,Safe (el label)) (instr:Instruction R N L K) :
    InstructionLabelsSafe Safe (renameInstruction er en el ek instr) := by
  cases instr <;> simp [renameInstruction,InstructionLabelsSafe,h]

#print axioms transition_pc_safe
#print axioms renameInstruction_labels_safe
end SchurFormal.Operational
