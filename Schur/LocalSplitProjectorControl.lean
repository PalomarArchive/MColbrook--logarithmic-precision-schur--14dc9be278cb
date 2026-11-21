module
public import Schur.LocalSplitControl
public import Schur.LocalSplitContext
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

@[expose] noncomputable def projectorFillStart (s : MachineState splitProgram) (b : ℕ) : MachineState splitProgram :=
  {s with
    pc := 3000,
    naturals := Function.update (Function.update s.naturals 3 (s.naturals 145)) 4 (s.naturals 146),
    reals := Function.update s.reals 0 (roundBits b 0)}

@[expose] noncomputable def projectorDiagonalStart (s : MachineState splitProgram) (b : ℕ) : MachineState splitProgram :=
  {s with
    pc := 3020,
    naturals := Function.update (Function.update (Function.update s.naturals 3 (s.naturals 128)) 4 (s.naturals 146)) 5 (2*(s.naturals 128+1)),
    reals := Function.update s.reals 0 (roundBits b 1)}

@[expose] noncomputable def projectorSubtractStart (s : MachineState splitProgram) : MachineState splitProgram :=
  {s with
    pc := 3040,
    naturals := Function.update (Function.update (Function.update (Function.update s.naturals 3 (s.naturals 145))
      4 (s.naturals 146)) 5 (s.naturals 144)) 6 (s.naturals 144)}

@[expose] noncomputable def projectorHalfStart (s : MachineState splitProgram) (b : ℕ) : MachineState splitProgram :=
  {s with
    pc := 3060,
    naturals := Function.update (Function.update (Function.update (Function.update s.naturals 3 (s.naturals 145))
      4 (s.naturals 144)) 5 0) 6 (s.naturals 144),
    reals := Function.update s.reals 1 (roundBits b (1/2))}

@[expose] noncomputable def projectorScanStart (s : MachineState splitProgram) : MachineState splitProgram :=
  {s with
    pc := 3080,
    naturals := Function.update (Function.update s.naturals 3 (s.naturals 145)) 4 (s.naturals 144),
    reals := Function.update (Function.update s.reals 0 (s.reals 160)) 1 (s.reals 129)}

theorem projector_fill_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ)
    (hpc : s.pc=2899) (hs : s.status=.running) (hp : s.precision=some b)
    (hf : s.naturals 108=0) (hz : s.naturals 157=0) :
    runFrom splitProgram A tape s 5=projectorFillStart s b := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hf,hz,newton_return,projectorFillStart,
    naturalOperation,Function.update_apply,split_program_constants,splitConstants]

theorem projector_diagonal_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ)
    (hpc : s.pc=3010) (hs : s.status=.running) (hp : s.precision=some b)
    (hz : s.naturals 157=0) (h1 : s.naturals 158=1) (h2 : s.naturals 159=2) :
    runFrom splitProgram A tape s 6=projectorDiagonalStart s b := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hz,h1,h2,fillI_return,projectorDiagonalStart,
    naturalOperation,Function.update_apply,split_program_constants,splitConstants,Nat.mul_comm]

theorem projector_subtract_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (hpc : s.pc=3030) (hs : s.status=.running)
    (hz : s.naturals 157=0) :
    runFrom splitProgram A tape s 6=projectorSubtractStart s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,diagonalI_return,projectorSubtractStart,
    naturalOperation,Function.update_apply]

theorem projector_half_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ)
    (hpc : s.pc=3058) (hs : s.status=.running) (hp : s.precision=some b)
    (hz : s.naturals 157=0) :
    runFrom splitProgram A tape s 6=projectorHalfStart s b := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hz,subtract_return,projectorHalfStart,
    naturalOperation,Function.update_apply,split_program_constants,splitConstants]

theorem projector_scan_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (hpc : s.pc=3078) (hs : s.status=.running)
    (hz : s.naturals 157=0) :
    runFrom splitProgram A tape s 5=projectorScanStart s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,half_return,projectorScanStart,
    naturalOperation,Function.update_apply]

theorem projector_fixed_frames (s : MachineState splitProgram) (b : ℕ) (hs : s.status=.running) :
    SplitCallFrame s (projectorFillStart s b) ∧ SplitCallFrame s (projectorDiagonalStart s b) ∧
    SplitCallFrame s (projectorSubtractStart s) ∧ SplitCallFrame s (projectorHalfStart s b) ∧
    SplitCallFrame s (projectorScanStart s) := by
  have natFrame : ∀ (r : Fin 192), 128 ≤ r.val → r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 6:=by
    intro r hr
    repeat' constructor
    all_goals intro h;have hv:=congrArg Fin.val h;norm_num at hv;omega
  have realFrame : ∀ (r : Fin 192), 64 ≤ r.val → r ≠ 0 ∧ r ≠ 1:=by
    intro r hr
    constructor
    all_goals intro h;have hv:=congrArg Fin.val h;norm_num at hv;omega
  repeat' constructor
  all_goals first
    | exact hs
    | rfl
    | intro r hr;have h:=natFrame r hr;simp [projectorFillStart,projectorDiagonalStart,projectorSubtractStart,
        projectorHalfStart,projectorScanStart,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
    | intro r hr;have h:=realFrame r hr;simp [projectorFillStart,projectorDiagonalStart,projectorSubtractStart,
        projectorHalfStart,projectorScanStart,Function.update_apply,h.1,h.2]

theorem projector_frame_trans (s t u : MachineState splitProgram)
    (h : SplitCallFrame s t) (g : SplitCallFrame t u) : SplitCallFrame s u :=
  ⟨g.status,g.precision.trans h.precision,g.bits.trans h.bits,
    fun r hr=>(g.naturals r hr).trans (h.naturals r hr),
    fun r hr=>(g.reals r hr).trans (h.reals r hr)⟩

end SchurFormal.LocalSplitVM
