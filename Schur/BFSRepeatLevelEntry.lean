module
public import Schur.BFSRepeatPhases
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

theorem repeat_level_control_entry {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (repeatProgram k))
    (hpc : s.pc=repeatLabel k 4 (by decide)) (hs : s.status=.running)
    (nonscalar : s.naturals 8≠s.naturals 0) (below : s.naturals 58<s.naturals 59)
    (two : s.naturals 29=2) :
    runFrom (repeatProgram k) A tape s 4=levelEntryAfter k s := by
  let t:=scalarTestAfter k s
  let u:=depthTestAfter k t
  have first:=scalar_test_steps k A tape s hpc hs
  have tpc:t.pc=repeatLabel k 5 (by decide):=by simp [t,scalarTestAfter,nonscalar]
  have second:=depth_test_steps k A tape t tpc hs
  have tbelow:t.naturals 58<t.naturals 59:=below
  have upc:u.pc=repeatLabel k 6 (by decide):=by simp [u,depthTestAfter,tbelow]
  have third:=level_entry_steps k A tape u upc hs two
  change runFrom (repeatProgram k) A tape s (1+(1+2))=_
  rw [runFrom_add,first,runFrom_add,second,third]
  rfl

end SchurFormal.BFSRepeatVM
