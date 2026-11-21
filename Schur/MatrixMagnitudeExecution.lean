module
public import Schur.MatrixMagnitudeProgram
public section
namespace SchurFormal.MagnitudeScanVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def SliceSafe (s : MachineState scanProgram) (base first count : ℕ) : Prop :=
  ∀j,first ≤ j → j<count →
    realValue (s.reals 0)<realValue (s.memory (base+j)) ∧
    realValue (s.memory (base+j))<realValue (s.reals 1)

theorem sliceSafe_accepted (s : MachineState scanProgram) (base i first count : ℕ) :
    SliceSafe (accepted s base i) base first count ↔ SliceSafe s base first count := by
  simp [SliceSafe,accepted]

theorem sliceSafe_succ (s : MachineState scanProgram) (base i count : ℕ)
    (hgood : realValue (s.reals 0)<realValue (s.memory (base+i)) ∧
      realValue (s.memory (base+i))<realValue (s.reals 1)) :
    SliceSafe s base i count ↔ SliceSafe s base (i+1) count := by
  constructor
  · intro h j hj hjc
    exact h j (by omega) hjc
  · intro h j hj hjc
    by_cases heq:j=i
    · subst j;exact hgood
    · exact h j (by omega) hjc

theorem loop_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (fuel : ℕ) (s : MachineState scanProgram) (count base i : ℕ)
    (h : ScanReady s count base i) (hfuel : i+fuel=count) :
    ∃steps,steps ≤ 6*fuel+1 ∧
      (runFrom scanProgram A tape s steps).pc=12 ∧
      (runFrom scanProgram A tape s steps).status=.running ∧
      (runFrom scanProgram A tape s steps).naturals 9=
        if SliceSafe s base i count then 0 else 1 := by
  induction fuel generalizing s i with
  | zero =>
    have hi:count ≤ i := by omega
    have hsafe : SliceSafe s base i count := by intro j hj hjc;omega
    refine ⟨1,by omega,?_⟩
    rw [return_steps A tape s count base i h hi]
    exact ⟨rfl,h.status,by simpa [returned,hsafe] using h.flag⟩
  | succ fuel ih =>
    have hi:i<count := by omega
    by_cases hlo:realValue (s.reals 0)<realValue (s.memory (base+i))
    · by_cases hup:realValue (s.memory (base+i))<realValue (s.reals 1)
      · obtain ⟨steps,hsteps,hpc,hs,hflag⟩:=ih (accepted s base i) (i+1)
          (accepted_ready s count base i h) (by omega)
        have heq : SliceSafe (accepted s base i) base (i+1) count=SliceSafe s base i count :=
          propext ((sliceSafe_accepted s base i (i+1) count).trans
            (sliceSafe_succ s base i count ⟨hlo,hup⟩).symm)
        refine ⟨6+steps,by omega,?_⟩
        rw [runFrom_add,accepted_steps A tape s count base i h hi hlo hup]
        exact ⟨hpc,hs,by simpa only [heq] using hflag⟩
      · have hbad:¬SliceSafe s base i count := by
          intro hh
          exact hup (hh i le_rfl hi).2
        refine ⟨6,by omega,?_⟩
        rw [rejected_upper_steps A tape s count base i h hi hlo hup]
        exact ⟨rfl,h.status,by simp [rejected,hbad]⟩
    · have hbad:¬SliceSafe s base i count := by
        intro hh
        exact hlo (hh i le_rfl hi).1
      refine ⟨5,by omega,?_⟩
      rw [rejected_lower_steps A tape s count base i h hi hlo]
      exact ⟨rfl,h.status,by simp [rejected,hbad]⟩

theorem scan_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState scanProgram) (count base : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running)
    (hc:s.naturals 3=count) (hb:s.naturals 4=base) :
    ∃steps,steps ≤ 6*count+5 ∧
      (runFrom scanProgram A tape s steps).pc=12 ∧
      (runFrom scanProgram A tape s steps).status=.running ∧
      (runFrom scanProgram A tape s steps).naturals 9=
        if SliceSafe s base 0 count then 0 else 1 := by
  obtain ⟨steps,hsteps,hret,hstatus,hflag⟩:=loop_return A tape count (initialized s)
    count base 0 (initialize_ready s count base hs hc hb) (by omega)
  refine ⟨4+steps,by omega,?_⟩
  rw [runFrom_add,initialize_steps A tape s hpc hs]
  exact ⟨hret,hstatus,by simpa [SliceSafe,initialized] using hflag⟩

#print axioms sliceSafe_accepted
#print axioms sliceSafe_succ
#print axioms loop_return
#print axioms scan_entry_return
end SchurFormal.MagnitudeScanVM
