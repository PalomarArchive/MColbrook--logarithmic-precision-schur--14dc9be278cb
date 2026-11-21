module
public import Schur.CheckedNewtonInitialization
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] def rejected (s : MachineState newtonProgram) : MachineState newtonProgram :=
  {s with pc:=2499,naturals:=Function.update s.naturals 108 1}

theorem context_pc (s : MachineState newtonProgram) (pc : Fin 2500)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) :
    NewtonContext {s with pc:=pc} b m ybase rbase ubase xbase scratch N R := by
  cases h
  constructor <;> assumption

theorem initial_guard_accepted {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (hpc : s.pc=112) (hs : s.status=.running)
    (hz : s.naturals 104=0) (hflag : s.naturals 9=0) :
    runFrom newtonProgram A tape s 2={s with pc:=14} := by
  simp [runFrom,transition,hpc,hs,hz,hflag,initialScan_return]

theorem initial_guard_rejected {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (hpc : s.pc=112) (hs : s.status=.running)
    (hz : s.naturals 104=0) (hflag : s.naturals 9 ≠ 0) :
    runFrom newtonProgram A tape s 3=rejected s := by
  simp [runFrom,transition,hpc,hs,hz,hflag,initialScan_return,rejected]

theorem initial_guard_return {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (hb : 2 ≤ b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 96=m) (hy : s.naturals 97=ybase)
    (hr : s.naturals 98=rbase) (hu : s.naturals 99=ubase)
    (hx : s.naturals 100=xbase) (hw : s.naturals 101=scratch) (hN : s.naturals 102=N)
    (hlo : realValue (s.reals 32)=-(R^100/4)) (hhi : realValue (s.reals 33)=R^100/4)
    (hmem : ∀i j,memoryComplex s.memory ybase m i.val j.val=C i j)
    (storage : StorageInvariant s) :
    ∃steps,steps ≤ 12*m*m+21 ∧
      (runFrom newtonProgram A tape s steps).memory=s.memory ∧
      (runFrom newtonProgram A tape s steps).precision=s.precision ∧
      (runFrom newtonProgram A tape s steps).usedBits=s.usedBits ∧
      (if matrixMagnitudeSafe R C then
        NewtonReady (runFrom newtonProgram A tape s steps) b m ybase rbase ubase xbase scratch N R 0
       else
        (runFrom newtonProgram A tape s steps).pc=2499 ∧
        (runFrom newtonProgram A tape s steps).status=.running ∧
        (runFrom newtonProgram A tape s steps).naturals 108=1) := by
  let u := initialized s b
  have hinit := initialize_steps A tape s b hpc hs hp
  have cu := initialized_context s b m ybase rbase ubase xbase scratch N R hb hs hp hm hy hr hu hx hw hN hlo hhi
  have inputs := initialized_scan_inputs s b m ybase R hm hy hlo hhi
  let e := initialScanEmbedding
  have hLowR : ∀i,(e.reals i).val < 32 := by
    intro i
    change 0+i.val < 32
    have hi : i.val < 3 := i.isLt
    omega
  have hLowN : ∀i,(e.naturals i).val < 96 := by
    intro i
    change 0+i.val < 96
    have hi : i.val < 10 := i.isLt
    omega
  obtain ⟨steps,hsteps,frame,hret,hflag,hMemory⟩ := scan_call e (fun _ h=>h) hLowR hLowN A tape u
    ybase R C rfl cu.status inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1 hmem
  let t := runFrom newtonProgram A tape u steps
  have ct : NewtonContext t b m ybase rbase ubase xbase scratch N R :=
    context_call u t b m ybase rbase ubase xbase scratch N R cu frame
  have counter : t.naturals 103=0 := (frame.naturals 103 (by decide)).trans inputs.2.2.2.2
  have flag : t.naturals 9=(if matrixMagnitudeSafe R C then 0 else 1) := hflag
  have hToT : runFrom newtonProgram A tape s (13+steps)=t := by
    rw [SchurFormal.Operational.runFrom_add,hinit]
  by_cases hSafe : matrixMagnitudeSafe R C
  · have accepted := initial_guard_accepted A tape t hret frame.status ct.zero (by simpa [hSafe] using flag)
    have hRun : runFrom newtonProgram A tape s (13+steps+2)={t with pc:=14} := by
      rw [SchurFormal.Operational.runFrom_add,hToT,accepted]
    have endStorage : StorageInvariant ({t with pc:=14}) := by
      rw [←hRun]
      exact runFrom_storageInvariant newtonProgram A tape s storage _
    refine ⟨13+steps+2,by omega,?_⟩
    rw [hRun]
    refine ⟨hMemory,frame.precision,frame.bits,?_⟩
    simp only [hSafe,ite_true]
    exact ⟨context_pc t 14 b m ybase rbase ubase xbase scratch N R ct,endStorage,rfl,counter⟩
  · have hNonzero : t.naturals 9 ≠ 0 := by rw [flag];simp [hSafe]
    have hReject := initial_guard_rejected A tape t hret frame.status ct.zero hNonzero
    have hRun : runFrom newtonProgram A tape s (13+steps+3)=rejected t := by
      rw [SchurFormal.Operational.runFrom_add,hToT,hReject]
    refine ⟨13+steps+3,by omega,?_⟩
    rw [hRun]
    refine ⟨hMemory,frame.precision,frame.bits,?_⟩
    simp [hSafe,rejected,ct.status]

#print axioms context_pc
#print axioms initial_guard_accepted
#print axioms initial_guard_rejected
#print axioms initial_guard_return
end SchurFormal.CheckedNewtonVM
