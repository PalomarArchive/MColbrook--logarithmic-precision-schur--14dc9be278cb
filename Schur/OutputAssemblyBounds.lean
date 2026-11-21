module
public import Schur.OutputAssemblyInitialBounds
public import Schur.OutputAssemblyNormalBounds
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.OutputAssemblyVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem output_entry_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (b n mode qbase tbase base M:ℕ)
    (hn0:1≤n) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hmode:s.naturals 33=mode)
    (hq:s.naturals 34=qbase) (ht:s.naturals 35=tbase) (ho:s.naturals 36=base)
    (hqSep:mode≠0 → qbase+2*n*n≤base) (htSep:mode≠0 → tbase+2*n*n≤base)
    (hM:4≤M) (hNat:∀r,s.naturals r≤M) (hend:base+4*(n+1)*n≤M):
    ∃steps,steps≤128*(n+1)^2 ∧
      (runFrom outputProgram A tape s steps).pc=250 ∧
      (runFrom outputProgram A tape s steps).status=.running ∧
      (runFrom outputProgram A tape s steps).usedBits=s.usedBits ∧
      (∀r,(runFrom outputProgram A tape s steps).naturals r≤M) ∧
      ∀t,t≤steps → ∀r,(runFrom outputProgram A tape s t).naturals r≤M^(2^20):=by
  by_cases hm0:mode=0
  · have hmz:s.naturals 33=0:=hmode.trans hm0
    have hv:=output_initial_entry A tape s b n qbase tbase base hpc hs hp hn hmz hq ht ho
    have hb:=output_initial_natural_bounds A tape s b n qbase tbase base M hn0 hpc hs hp hn hmz hq ht ho hM hNat hend
    exact ⟨16*n^2+5*n+22,by nlinarith,hv.2.1,hv.1.status,hv.2.2.1,hb.1,hb.2⟩
  · have hv:=output_normal_entry A tape s b n mode qbase tbase base hpc hs hp hn hmode hm0 hq ht ho (hqSep hm0) (htSep hm0)
    have hb:=output_normal_natural_bounds A tape s b n mode qbase tbase base M hpc hs hp hn hmode hm0 hq ht ho
      hM hNat (by nlinarith)
    exact ⟨48*n^2+38,by nlinarith,hv.2.1,hv.1.status,hv.2.2.1,hb.1,hb.2⟩

theorem output_all_naturals_bound {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (steps M:ℕ)
    (hpc:(runFrom outputProgram A tape s steps).pc=250)
    (hPrefix:∀t,t≤steps → ∀r,(runFrom outputProgram A tape s t).naturals r≤M):
    ∀t,∀r,(runFrom outputProgram A tape s t).naturals r≤M:=by
  intro t r
  by_cases ht:t≤steps
  · exact hPrefix t ht r
  · have hc:outputProgram.code (runFrom outputProgram A tape s steps).pc=.halt 36:=by
      rw [hpc];exact output_code_250
    rw [show t=steps+(t-steps) by omega,runFrom_add,runFrom_halt_naturals A tape _ 36 hc]
    exact hPrefix steps le_rfl r

end SchurFormal.OutputAssemblyVM
