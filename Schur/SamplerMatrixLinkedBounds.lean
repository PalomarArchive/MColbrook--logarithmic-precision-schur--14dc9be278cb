module
public import Schur.SamplerMatrixConditionalBounds
public import Schur.SubroutineReturnBounds
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.Operational
open SchurFormal.SamplerMatrixVM SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem linked_sampler_matrix_natural_bounds {Q:Program}
    (e:SubroutineEmbedding matrixProgram Q) (hactive:∀pc,pc≠449→e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState Q) (start b width J ell count base used entryCap M steps:ℕ)
    (hell1:1≤ell) (hem:ell≤width) (hb:2≤b) (hwb:width≤b) (hJpos:1≤J)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals (e.naturals 3)=width) (hJ:s.naturals (e.naturals 4)=J)
    (hell:s.naturals (e.naturals 5)=ell) (hc:s.naturals (e.naturals 6)=count)
    (hbase:s.naturals (e.naturals 7)=base) (hu:s.naturals (e.naturals 8)=used)
    (hE:s.naturals (e.naturals 9)=entryCap) (hbits:s.usedBits=start)
    (hcap:used+count≤entryCap→start+2*width*count≤cap)
    (h2:realValue (s.reals (e.reals 13))=samplerReducedLog b J 2)
    (hpi:realValue (s.reals (e.reals 22))=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (res:MatrixNaturalResources M width J) (hNat:∀r,s.naturals r≤M)
    (hEnd:base+2*count≤M) (hreserve:used+count≤M)
    (hReturn:(runFrom matrixProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=449)
    (hStatus:(runFrom matrixProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running) :
    (∀u,u≤steps→∀r,(runFrom Q A tape s u).naturals r≤M^(2^16)) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨chosen,hChosen,pc,status,endNat,through⟩:=matrix_entry_natural_bounds_conditional_cap A tape src
    start b width J ell count base used entryCap M hell1 hem hb hwb hJpos rfl hs hp
    hw hJ hell hc hbase hu hE hbits hcap h2 hpi hscaled res (fun r=>hNat (e.naturals r)) hEnd hreserve
  have heq:=active_return_time_unique A tape src 449 0 matrix_program_return chosen steps pc status hReturn hStatus
  subst chosen
  constructor
  · apply subroutine_prefix_naturals_bound e 449 0 matrix_program_return hactive A tape s steps
      (M^(2^16)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact through
  · exact subroutine_return_naturals_bound e 449 0 matrix_program_return hactive A tape s steps M hpc hStatus hNat endNat

#print axioms linked_sampler_matrix_natural_bounds
end SchurFormal.Operational
