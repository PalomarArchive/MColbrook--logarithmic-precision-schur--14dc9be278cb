module
public import Schur.SamplerMatrixCallBounds
public import Schur.SamplerMatrixPhaseBounds
public import Schur.SamplerMatrixIteration
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem matrix_iteration_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState matrixProgram) (start b width J ell count base used entryCap i M : ℕ)
    (h : MatrixReady s start b width J ell count base used entryCap i)
    (hi : i < count) (hell1 : 1 ≤ ell) (hem : ell ≤ width) (hb : 2 ≤ b)
    (hwb : width ≤ b) (hJpos : 1 ≤ J)
    (hcap : start+2*width*count ≤ cap)
    (hscaled : roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (res : MatrixNaturalResources M width J) (hNat : ∀r,s.naturals r ≤ M)
    (hEnd : base+2*count ≤ M) :
    ∃steps,steps ≤ 512*(width+J+1) ∧
      (∀r,(runFrom matrixProgram A tape s steps).naturals r ≤ M) ∧
      (∀t,t ≤ steps → ∀r,(runFrom matrixProgram A tape s t).naturals r ≤ M^(2^16)) ∧
      (MatrixReady (runFrom matrixProgram A tape s steps)
          start b width J ell count base used entryCap (i+1) ∨
       ((runFrom matrixProgram A tape s steps).pc=449 ∧
        (runFrom matrixProgram A tape s steps).status=.running)) := by
  let u := prepared s
  have hprep := prepare_steps A tape s h.pc h.status (by rw [h.index,h.size];exact hi) h.zero
  have hUNat := prepared_naturals_bound s M hNat
  have hfit : start+2*width*i+2*width ≤ cap := by
    have hm := Nat.mul_le_mul_left (2*width) (show i+1 ≤ count by omega)
    nlinarith
  obtain ⟨steps,hsteps,hpc,hs,hp,hmem,hbits,hvalue,h2,hpi,hn,ha,hreset,hprefix⟩ :=
    matrix_entry_call_with_bounds A tape u (start+2*width*i) width ell b J
      hell1 hem hb hwb hJpos rfl h.status h.precision
      (by simp [u,prepared,h.sampleWidth]) (by simp [u,prepared,h.cutoff])
      (by simp [u,prepared,h.terms]) h.bits hfit h.logTwo h.pi hscaled
      M res.two hUNat res.words res.series res.entryLiteral res.pairLiteral
      res.binadeLiteral res.logLiteral res.trigLiteral
  let t := runFrom matrixProgram A tape u steps
  change t.usedBits=start+2*width*i+2*width at hbits
  change t.reals 13=s.reals 13 at h2
  change t.reals 22=s.reals 22 at hpi
  have houter : ∀r:Fin 64,r.val < 32 → t.naturals r=s.naturals r := by
    intro r hr
    exact (hn r hr).trans (matrix_prepared_natural s r hr)
  have hz : t.naturals 10=0 := (houter 10 (by decide)).trans h.zero
  have hHead := prefix_naturals_append A tape s u 4 steps (M^(2^16)) hprep
    (matrix_small_prefix A tape s M 4 res.two res.matrixLiteral hNat (by decide)) hprefix
  by_cases hflag : t.naturals 55=0
  · have hbase : t.naturals 7=base := (houter 7 (by decide)).trans h.destination
    have hindex : t.naturals 13=i := (houter 13 (by decide)).trans h.index
    have hone : t.naturals 11=1 := (houter 11 (by decide)).trans h.one
    have htwo : t.naturals 12=2 := (houter 12 (by decide)).trans h.two
    have hstored := entry_stored_steps A tape t base i hpc hs hz hflag hbase hindex hone htwo
    have hready := matrix_stored_ready s t start b width J ell count base used entryCap i
      h hs hp hbits h2 hpi houter
    have hcount : count ≤ M := by rw [←h.size];exact hNat 6
    have hFinal := stored_naturals_bound t base i M hreset (by omega) (by omega)
    have hAll := prefix_naturals_append A tape s t (4+steps) 8 (M^(2^16))
      (by rw [runFrom_add,hprep]) hHead
      (matrix_small_prefix A tape t M 8 res.two res.matrixLiteral hreset (by decide))
    refine ⟨4+steps+8,by nlinarith,?_,hAll,?_⟩
    · rw [show 4+steps+8=4+(steps+8) by omega,runFrom_add,hprep,runFrom_add,hstored]
      exact hFinal
    · rw [show 4+steps+8=4+(steps+8) by omega,runFrom_add,hprep,runFrom_add,hstored]
      exact Or.inl hready
  · have hrejected := entry_rejected_steps A tape t hpc hs hz hflag
    have hFinal := rejected_naturals_bound t M res.two hreset
    have hAll := prefix_naturals_append A tape s t (4+steps) 3 (M^(2^16))
      (by rw [runFrom_add,hprep]) hHead
      (matrix_small_prefix A tape t M 3 res.two res.matrixLiteral hreset (by decide))
    refine ⟨4+steps+3,by nlinarith,?_,hAll,?_⟩
    · rw [show 4+steps+3=4+(steps+3) by omega,runFrom_add,hprep,runFrom_add,hrejected]
      exact hFinal
    · rw [show 4+steps+3=4+(steps+3) by omega,runFrom_add,hprep,runFrom_add,hrejected]
      exact Or.inr ⟨rfl,hs⟩

#print axioms matrix_iteration_natural_bounds
end SchurFormal.SamplerMatrixVM
