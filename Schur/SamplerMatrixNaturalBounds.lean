module
public import Schur.SamplerMatrixIterationBounds
public import Schur.SamplerMatrixExecution
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem matrix_loop_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap) (fuel : ℕ)
    (s : MachineState matrixProgram) (start b width J ell count base used entryCap i M : ℕ)
    (h : MatrixReady s start b width J ell count base used entryCap i)
    (hfuel : i+fuel=count) (hell1 : 1 ≤ ell) (hem : ell ≤ width) (hb : 2 ≤ b)
    (hwb : width ≤ b) (hJpos : 1 ≤ J)
    (hcap : start+2*width*count ≤ cap)
    (hscaled : roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (res : MatrixNaturalResources M width J) (hNat : ∀r,s.naturals r ≤ M)
    (hEnd : base+2*count ≤ M) :
    ∃steps,steps ≤ 512*fuel*(width+J+1)+2 ∧
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      (∀r,(runFrom matrixProgram A tape s steps).naturals r ≤ M) ∧
      (∀t,t ≤ steps → ∀r,(runFrom matrixProgram A tape s t).naturals r ≤ M^(2^16)) := by
  induction fuel generalizing s i with
  | zero =>
    have hdone := complete_steps A tape s h.pc h.status
      (by rw [h.size,h.index];omega) h.zero
    refine ⟨2,by simp,?_,?_,?_,?_⟩
    · rw [hdone];rfl
    · rw [hdone];exact h.status
    · rw [hdone];exact completed_naturals_bound s M hNat
    · exact matrix_small_prefix A tape s M 2 res.two res.matrixLiteral hNat (by decide)
  | succ fuel ih =>
    have hi : i < count := by omega
    obtain ⟨steps,hsteps,hreset,hprefix,hout⟩ := matrix_iteration_natural_bounds A tape s
      start b width J ell count base used entryCap i M h hi hell1 hem hb hwb hJpos
      hcap hscaled res hNat hEnd
    cases hout with
    | inl hready =>
      obtain ⟨more,hmore,hpc,hs,hresetNext,hprefixNext⟩ := ih
        (runFrom matrixProgram A tape s steps) (i+1) hready (by omega) hreset
      refine ⟨steps+more,by nlinarith,?_,?_,?_,?_⟩
      · rw [runFrom_add];exact hpc
      · rw [runFrom_add];exact hs
      · rw [runFrom_add];exact hresetNext
      · exact prefix_naturals_append A tape s _ steps more (M^(2^16))
          rfl hprefix hprefixNext
    | inr hfailed =>
      exact ⟨steps,by nlinarith,hfailed.1,hfailed.2,hreset,hprefix⟩

theorem matrix_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState matrixProgram) (start b width J ell count base used entryCap M : ℕ)
    (hell1 : 1 ≤ ell) (hem : ell ≤ width) (hb : 2 ≤ b)
    (hwb : width ≤ b) (hJpos : 1 ≤ J)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hJ : s.naturals 4=J) (hell : s.naturals 5=ell)
    (hc : s.naturals 6=count) (hbase : s.naturals 7=base)
    (hu : s.naturals 8=used) (hE : s.naturals 9=entryCap) (hbits : s.usedBits=start)
    (hcap : start+2*width*count ≤ cap)
    (h2 : realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi : realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled : roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (res : MatrixNaturalResources M width J) (hNat : ∀r,s.naturals r ≤ M)
    (hEnd : base+2*count ≤ M) (hreserve : used+count ≤ M) :
    ∃steps,steps ≤ 512*count*(width+J+1)+10 ∧
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      (∀r,(runFrom matrixProgram A tape s steps).naturals r ≤ M) ∧
      (∀t,t ≤ steps → ∀r,(runFrom matrixProgram A tape s t).naturals r ≤ M^(2^16)) := by
  let u := initialized s
  have hinit := initialize_steps A tape s hpc hs
  have hUNat : ∀r,u.naturals r ≤ M := initialized_naturals_bound s M res.two hNat
    (by rw [hu,hc];exact hreserve)
  have hures : u.naturals 16=used+count := by simp [u,initialized,hu,hc]
  have hue : u.naturals 9=entryCap := by simp [u,initialized,hE]
  have hHead := matrix_small_prefix A tape s M 8 res.two res.matrixLiteral hNat (by decide)
  by_cases hfit : used+count ≤ entryCap
  · have hguard := guard_accepted_steps A tape u rfl hs (by rw [hures,hue];exact hfit)
    let v : MachineState matrixProgram := {u with pc:=7}
    have hv := matrix_initialized_ready s start b width J ell count base used entryCap
      hs hp hw hJ hell hc hbase hu hE hbits h2 hpi
    obtain ⟨steps,hsteps,hret,hstatus,hreset,hprefix⟩ :=
      matrix_loop_natural_bounds A tape count v start b width J ell count base used entryCap 0 M
        hv (by omega) hell1 hem hb hwb hJpos hcap hscaled res hUNat hEnd
    have hToV : runFrom matrixProgram A tape s 8=v := by
      rw [show (8:ℕ)=6+2 by decide,runFrom_add,hinit,hguard]
    refine ⟨8+steps,by nlinarith,?_,?_,?_,?_⟩
    · rw [runFrom_add,hToV];exact hret
    · rw [runFrom_add,hToV];exact hstatus
    · rw [runFrom_add,hToV];exact hreset
    · exact prefix_naturals_append A tape s v 8 steps (M^(2^16)) hToV hHead hprefix
  · have hguard := guard_rejected_steps A tape u rfl hs
      (by rw [hue,hures];omega)
    have hEndRun : runFrom matrixProgram A tape s 8=rejected u := by
      rw [show (8:ℕ)=6+2 by decide,runFrom_add,hinit,hguard]
    refine ⟨8,by nlinarith,?_,?_,?_,hHead⟩
    · rw [hEndRun];rfl
    · rw [hEndRun];exact hs
    · rw [hEndRun];exact rejected_naturals_bound u M res.two hUNat

theorem matrix_all_naturals_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState matrixProgram) (steps M : ℕ)
    (hpc : (runFrom matrixProgram A tape s steps).pc=449)
    (hprefix : ∀t,t ≤ steps → ∀r,(runFrom matrixProgram A tape s t).naturals r ≤ M) :
    ∀t,∀r,(runFrom matrixProgram A tape s t).naturals r ≤ M :=
  runFrom_bound_of_active_return A tape s steps M 449 0 matrix_program_return hpc hprefix

#print axioms matrix_loop_natural_bounds
#print axioms matrix_entry_natural_bounds
#print axioms matrix_all_naturals_bound
end SchurFormal.SamplerMatrixVM
