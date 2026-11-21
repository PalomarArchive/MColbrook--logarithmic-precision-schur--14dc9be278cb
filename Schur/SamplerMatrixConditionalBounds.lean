module
public import Schur.SamplerMatrixNaturalBounds
public import Schur.SamplerMatrixConditionalCap
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem matrix_entry_natural_bounds_conditional_cap {n cap : ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap M:ℕ)
    (hell1:1≤ell) (hem:ell≤width) (hb:2≤b) (hwb:width≤b) (hJpos:1≤J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hJ:s.naturals 4=J) (hell:s.naturals 5=ell)
    (hc:s.naturals 6=count) (hbase:s.naturals 7=base)
    (hu:s.naturals 8=used) (hE:s.naturals 9=entryCap) (hbits:s.usedBits=start)
    (hcap:used+count≤entryCap→start+2*width*count≤cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (res:MatrixNaturalResources M width J) (hNat:∀r,s.naturals r≤M)
    (hEnd:base+2*count≤M) (hreserve:used+count≤M) :
    ∃steps≤512*count*(width+J+1)+10,
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      (∀r,(runFrom matrixProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps→∀r,(runFrom matrixProgram A tape s u).naturals r≤M^(2^16) := by
  by_cases fit:used+count≤entryCap
  · exact matrix_entry_natural_bounds A tape s start b width J ell count base used entryCap M
      hell1 hem hb hwb hJpos hpc hs hp hw hJ hell hc hbase hu hE hbits (hcap fit)
      h2 hpi hscaled res hNat hEnd hreserve
  · let u:=initialized s
    have init:=initialize_steps A tape s hpc hs
    have uNat:∀r,u.naturals r≤M:=initialized_naturals_bound s M res.two hNat
      (by rw [hu,hc];exact hreserve)
    have reserve:u.naturals 16=used+count:=by simp [u,initialized,hu,hc]
    have entry:u.naturals 9=entryCap:=by simp [u,initialized,hE]
    have guard:=guard_rejected_steps A tape u rfl hs (by rw [entry,reserve];omega)
    have execution:runFrom matrixProgram A tape s 8=rejected u:=by
      rw [show (8:ℕ)=6+2 by decide,runFrom_add,init,guard]
    refine ⟨8,by nlinarith,?_,?_,?_,matrix_small_prefix A tape s M 8 res.two res.matrixLiteral hNat (by decide)⟩
    · rw [execution];rfl
    · rw [execution];exact hs
    · rw [execution];exact rejected_naturals_bound u M res.two uNat

#print axioms matrix_entry_natural_bounds_conditional_cap
end SchurFormal.SamplerMatrixVM
