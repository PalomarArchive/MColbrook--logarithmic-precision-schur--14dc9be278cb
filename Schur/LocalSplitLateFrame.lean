module
public import Schur.LocalSplitControl
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_frame_trans (s t u : MachineState splitProgram)
    (fst : SplitCallFrame s t) (snd : SplitCallFrame t u) : SplitCallFrame s u :=
  ⟨snd.status,snd.precision.trans fst.precision,snd.bits.trans fst.bits,
    fun r hr=>(snd.naturals r hr).trans (fst.naturals r hr),
    fun r hr=>(snd.reals r hr).trans (fst.reals r hr)⟩

inductive SplitLatePhase where
  | sample | multiply | product | factor | left | triangular
@[expose] def lateStart : SplitLatePhase→Fin 6000
  | .sample=>3782 | .multiply=>3880 | .product=>3912
  | .factor=>5500 | .left=>5522 | .triangular=>5542
@[expose] def lateLength : SplitLatePhase→ℕ
  | .multiply=>5 | .product=>8 | .triangular=>5 | _=>6
@[expose] def lateFlag : SplitLatePhase→Fin 192
  | .multiply=>157 | .factor=>63 | _=>9

theorem split_late_control_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (phase : SplitLatePhase)
    (hpc : s.pc=lateStart phase) (hs : s.status=.running)
    (hz : s.naturals 157=0) (hf : s.naturals (lateFlag phase)=0) :
    SplitCallFrame s (runFrom splitProgram A tape s (lateLength phase)) := by
  cases phase <;> simp only [lateStart,lateLength,lateFlag] at hpc hf ⊢
  all_goals constructor
  all_goals try simp [runFrom,transition,hpc,hs,hz,hf,scanO_return,multiply_return,scanA_return,
    factor_return,scanU_return,scanR_return]
  all_goals
    intro r hr
    have hr64 : 64≤r.val := by omega
    simp [runFrom,transition,hpc,hs,hz,hf,scanO_return,multiply_return,scanA_return,
      factor_return,scanU_return,scanR_return,naturalOperation,Function.update_apply]
    split_ifs <;> first
      | rfl
      | (simp_all only [Fin.ext_iff]; norm_num [splitProgram,linkedProgram,splitShape] at * <;> omega)

#print axioms split_frame_trans
#print axioms split_late_control_frame
end SchurFormal.LocalSplitVM
