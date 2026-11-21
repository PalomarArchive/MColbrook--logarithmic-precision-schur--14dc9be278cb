module
public import Schur.InitialFormationTotalCalls
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.ComponentArithmeticVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem component_loop_outside (op : RealOperation) (rightMemory : Bool)
    (b count left right out fuel i : ℕ) (s : MachineState (componentProgram op rightMemory))
    (hbound : i+fuel≤count) (a : ℕ) (ha : a<out ∨ out+count≤a) :
    (componentLoopState op rightMemory b left right out fuel i s).memory a=s.memory a := by
  classical
  induction fuel generalizing s i with
  | zero => rfl
  | succ fuel ih =>
    by_cases bad : op=.div ∧ realValue (rightEntry rightMemory s.memory right i (s.reals 1))=0
    · simp only [componentLoopState,if_pos bad,rejected,loaded]
    · rw [componentLoopState,if_neg bad]
      have recur:=ih (i+1) (entryAfter op rightMemory b left right out i s) (by omega)
      have different : a≠out+i:=by rcases ha with ha | ha <;>omega
      exact recur.trans (by simp [entryAfter,Function.update_apply,different])

theorem component_all_paths_outside_at_return (op : RealOperation) (rightMemory : Bool)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out steps : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=count) (hl : s.naturals 4=left)
    (hr : s.naturals 5=right) (ho : s.naturals 6=out)
    (hReturn : (runFrom (componentProgram op rightMemory) A tape s steps).pc=18)
    (hStatus : (runFrom (componentProgram op rightMemory) A tape s steps).status=.running) :
    ∀a,a<out ∨ out+count≤a →
      (runFrom (componentProgram op rightMemory) A tape s steps).memory a=s.memory a := by
  obtain ⟨chosen,hchosen,execution,pc,status,_⟩:=component_entry_return op rightMemory A tape s
    b count left right out hpc hs hp hc hl hr ho
  have eq:=active_return_time_unique A tape s 18 0 rfl chosen steps pc status hReturn hStatus
  subst chosen
  rw [execution]
  intro a ha
  exact component_loop_outside op rightMemory b count left right out count 0
    (initialized op rightMemory b s) (by omega) a ha

theorem formation_component_all_paths_framed_call (op : RealOperation) (rightMemory : Bool)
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
        result.naturals (e.naturals 11)≤1 ∧
        ∀a,a<out ∨ out+count≤a → result.memory a=s.memory a := by
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,_,pc,status,flag⟩:=component_entry_return op rightMemory A tape src
    b count left right out rfl hs hp hc hl hR ho
  have metadata:=component_metadata op rightMemory A tape src steps
  have frame:=formation_call_transfer e (by simp) (by simp) hn hr 18 0 rfl active A tape s steps hpc
    ⟨pc,status,metadata.1⟩
  have outside:=component_all_paths_outside_at_return op rightMemory A tape src b count left right out steps
    rfl hs hp hc hl hR ho pc status
  refine ⟨steps,hsteps,frame.1,frame.2.1,frame.2.2.2.1.trans metadata.2,?_,?_⟩
  · rw [frame.2.2.2.2.2 11]
    exact flag
  · intro a ha
    rw [frame.2.2.1]
    exact outside a ha

end SchurFormal.InitialFormationVM
