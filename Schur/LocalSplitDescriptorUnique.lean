module
public import Schur.LocalSplitRequestFlow
public import Schur.LocalSplitLinking
public import Schur.SamplerMatrixDescriptor
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem split_descriptor_code : splitProgram.code 3219=.jump 3207 := by
  have code:=samplerEmbedding.code (19:Fin 450) (by change (19:Fin 450)≠449;decide)
  rw [SamplerMatrixVM.matrix_program_descriptor] at code
  exact code

theorem descriptor_passed_never_repeated {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (hpc : s.pc=3219) (hs : s.status=.running)
    (steps : ℕ) (hsteps : 0<steps) : (runFrom splitProgram A tape s steps).pc≠3219 := by
  let next:MachineState splitProgram:={s with pc:=3207}
  have first:runFrom splitProgram A tape s 1=next:=by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hpc,hs,split_descriptor_code,next]
  have entered:PostRequestLabel next.pc:=by norm_num [next,PostRequestLabel]
  have safe:=split_after_request_pc_safe A tape next entered (steps-1)
  have execution:runFrom splitProgram A tape s steps=runFrom splitProgram A tape next (steps-1):=by
    calc
      runFrom splitProgram A tape s steps = runFrom splitProgram A tape s (1+(steps-1)) := by congr 1;omega
      _ = runFrom splitProgram A tape next (steps-1) := by rw [runFrom_add,first]
  rw [←execution] at safe
  intro repeated
  rw [repeated] at safe
  norm_num [PostRequestLabel] at safe

theorem descriptor_index_unique {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (i j : ℕ)
    (hi : (runFrom splitProgram A tape s i).pc=3219)
    (hsi : (runFrom splitProgram A tape s i).status=.running)
    (hj : (runFrom splitProgram A tape s j).pc=3219)
    (hsj : (runFrom splitProgram A tape s j).status=.running) : i=j := by
  by_contra different
  rcases lt_or_gt_of_ne different with less | greater
  · have impossible:=descriptor_passed_never_repeated A tape (runFrom splitProgram A tape s i) hi hsi (j-i) (by omega)
    apply impossible
    rw [←runFrom_add,show i+(j-i)=j by omega]
    exact hj
  · have impossible:=descriptor_passed_never_repeated A tape (runFrom splitProgram A tape s j) hj hsj (i-j) (by omega)
    apply impossible
    rw [←runFrom_add,show j+(i-j)=i by omega]
    exact hi

#print axioms split_descriptor_code
#print axioms descriptor_passed_never_repeated
#print axioms descriptor_index_unique
end SchurFormal.LocalSplitVM.RequestFlow
