module
public import Schur.InitialFormationFrames
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.ComponentArithmeticVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem formation_component_all_paths_call (op : RealOperation) (rightMemory : Bool)
    (e : SubroutineEmbedding (componentProgram op rightMemory) formationProgram)
    (hn : ∀i,(e.naturals i).val=i.val) (hr : ∀i,(e.reals i).val=i.val)
    (active : ∀pc,pc≠18 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b count left right out : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals (e.naturals 3)=count) (hl : s.naturals (e.naturals 4)=left)
    (hR : s.naturals (e.naturals 5)=right) (ho : s.naturals (e.naturals 6)=out) :
    ∃steps≤10*count+6,
      let result:=runFrom formationProgram A tape s steps
      FormationCallFrame s result ∧ result.pc=e.labels 18 ∧ result.usedBits=s.usedBits ∧
        result.naturals (e.naturals 11)≤1 := by
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,_,pc,status,flag⟩:=component_entry_return op rightMemory A tape src
    b count left right out rfl hs hp hc hl hR ho
  have metadata:=component_metadata op rightMemory A tape src steps
  have frame:=formation_call_transfer e (by simp) (by simp) hn hr 18 0 rfl active A tape s steps hpc
    ⟨pc,status,metadata.1⟩
  refine ⟨steps,hsteps,frame.1,frame.2.1,frame.2.2.2.1.trans metadata.2,?_⟩
  rw [frame.2.2.2.2.2 11]
  exact flag

theorem formation_divide_reject_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (hpc : s.pc=718) (hs : s.status=.running)
    (hf : s.naturals 11≠0) (h1 : s.naturals 141=1) :
    runFrom formationProgram A tape s 3=formationRejected s := by
  have failed : ¬s.naturals 11<1:=by omega
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,h1,failed,formationRejected,
    formation_divide_return_code,formation_code_719,formation_code_880]

end SchurFormal.InitialFormationVM
