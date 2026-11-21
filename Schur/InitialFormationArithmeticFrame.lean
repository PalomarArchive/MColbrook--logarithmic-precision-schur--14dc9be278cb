module
public import Schur.InitialFormationFrames
public import Schur.InitialFormationDivide
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.ComponentArithmeticVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem component_frame_at_return (op : RealOperation) (rightMemory : Bool) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (componentProgram op rightMemory)) (b count left right out steps : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=count) (hl : s.naturals 4=left)
    (hr : s.naturals 5=right) (ho : s.naturals 6=out)
    (hleft : out≤left ∨ left+count≤out)
    (hright : rightMemory=true → out≤right ∨ right+count≤out)
    (hdiv : ∀j,j<count → op=.div → realValue (rightEntry rightMemory s.memory right j (s.reals 1))≠0)
    (hReturn : (runFrom (componentProgram op rightMemory) A tape s steps).pc=18)
    (hStatus : (runFrom (componentProgram op rightMemory) A tape s steps).status=.running) :
    ∀a,a<out ∨ out+count≤a →
      (runFrom (componentProgram op rightMemory) A tape s steps).memory a=s.memory a := by
  obtain ⟨chosen,hchosen,pc,status,_,_,outside⟩:=component_entry_value_forward op rightMemory A tape s
    b count left right out hpc hs hp hc hl hr ho hleft hright hdiv
  have eq:=active_return_time_unique A tape s 18 0 rfl chosen steps pc status hReturn hStatus
  subst chosen
  exact outside

end SchurFormal.InitialFormationVM
