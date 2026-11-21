module
public import Schur.MatrixMagnitudeBounds
public import Schur.ComponentArithmeticBounds
public import Schur.NativeSubroutineBounds
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem linked_magnitude_scan_natural_bounds {Q:Program}
    (e:SubroutineEmbedding MagnitudeScanVM.scanProgram Q)
    (hactive:∀pc,pc≠12 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (count base steps M:ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running)
    (hc:s.naturals (e.naturals 3)=count) (hb:s.naturals (e.naturals 4)=base)
    (hfinish:(runFrom MagnitudeScanVM.scanProgram A tape
      (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hNat:∀r,s.naturals r≤M) (hcap:base+count+1≤M):
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M:=by
  have hPrefix:∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M:=by
    apply subroutine_prefix_naturals_bound e 12 0 rfl hactive A tape s steps M hpc hfinish hNat
    intro t ht r
    exact MagnitudeScanVM.scan_entry_all_naturals_bound A tape
      (projectState e.toRegisterEmbedding 0 s) count base M rfl hs hc hb
      (fun j=>hNat (e.naturals j)) hcap t r
  exact ⟨hPrefix,hPrefix steps le_rfl⟩

theorem linked_component_arithmetic_natural_bounds {Q:Program}
    (op:RealOperation) (rightMemory:Bool)
    (e:SubroutineEmbedding (ComponentArithmeticVM.componentProgram op rightMemory) Q)
    (hactive:∀pc,pc≠18 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (b count left right out steps M:ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hc:s.naturals (e.naturals 3)=count) (hl:s.naturals (e.naturals 4)=left)
    (hr:s.naturals (e.naturals 5)=right) (ho:s.naturals (e.naturals 6)=out)
    (hfinish:(runFrom (ComponentArithmeticVM.componentProgram op rightMemory) A tape
      (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hNat:∀r,s.naturals r≤M)
    (hleft:left+count+1≤M) (hright:right+count+1≤M) (hout:out+count+1≤M):
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M:=by
  have hPrefix:∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M:=by
    apply subroutine_prefix_naturals_bound e 18 0 rfl hactive A tape s steps M hpc hfinish hNat
    intro t ht r
    exact ComponentArithmeticVM.component_entry_all_naturals_bound op rightMemory A tape
      (projectState e.toRegisterEmbedding 0 s) b count left right out M rfl hs hp hc hl hr ho
      (fun j=>hNat (e.naturals j)) hleft hright hout t r
  exact ⟨hPrefix,hPrefix steps le_rfl⟩

#print axioms linked_magnitude_scan_natural_bounds
#print axioms linked_component_arithmetic_natural_bounds
end SchurFormal.Operational
