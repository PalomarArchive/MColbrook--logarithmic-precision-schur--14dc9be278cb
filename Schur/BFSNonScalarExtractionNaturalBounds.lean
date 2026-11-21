module
public import Schur.BFSExtractionNaturalBounds
public import Schur.BFSLevelBranches
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem nonscalar_extraction_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (m start M : ℕ)
    (hpc : s.pc=controlLabel k 16 (by decide)) (hs : s.status=.running)
    (hStart : s.naturals 3=start) (hStop : s.naturals 40=start+m) (hnonscalar : m≠1)
    (hflag : s.naturals 42=0) (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hEnd : s.naturals 14+2*m*m≤M) (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s ((20*m+4)*m+22)).naturals r≤M) ∧
    (∀u,u≤(20*m+4)*m+22 → ∀r,
      (runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64)) := by
  let d:=boundaryDecodeAfter k s
  have decode:=boundary_decode_steps k A tape s hpc hs hz h1 hflag
  have size:s.naturals 40-s.naturals 3=m:=by omega
  have pc:d.pc=controlLabel k 30 (by decide):=by simp [d,boundaryDecodeAfter,size,hnonscalar]
  have order:d.naturals 5=m:=by simp [d,boundaryDecodeAfter,size]
  have compact:d.naturals 14=s.naturals 14:=by simp [d,boundaryDecodeAfter,Fin.ext_iff]
  have zero:d.naturals 30=0:=by simpa [d,boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using hz
  have one:d.naturals 31=1:=by simpa [d,boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using h1
  have two:d.naturals 29=2:=by simpa [d,boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using h2
  have reset:=boundary_decode_natural_reset k s M hNat
  have bounds:=extraction_to_cells_natural_bounds k A tape d M pc hs zero one two hM reset
    (by rw [compact,order];exact hEnd) literal
  rw [order] at bounds
  have time:(20*m+4)*m+22=4+((20*m+4)*m+18):=by omega
  constructor
  · rw [time,runFrom_add,decode];exact bounds.1
  · rw [time]
    exact prefix_naturals_append A tape s d 4 _ (M^(2^64)) decode
      (sweep_fixed_prefix_naturals k A tape s M 4 hM literal hNat (by decide)) bounds.2

#print axioms nonscalar_extraction_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
