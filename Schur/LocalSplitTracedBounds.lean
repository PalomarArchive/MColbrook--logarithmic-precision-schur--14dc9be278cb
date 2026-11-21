module
public import Schur.LocalSplitDescriptorTrace
public import Schur.LocalSplitBounds
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem split_entry_all_paths_bounded_traced {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hdecode : 2*p.m+1<2^b) (hell : 1≤p.ell) (hem : p.ell≤p.width)
    (hwb : p.width≤b) (hJ : 1≤p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hpc : s.pc=0) (h : SplitInputs s b p used) (storage : StorageInvariant s)
    (hsep : p.input+2*p.m*p.m≤p.work) (hBasis : p.basis+2*p.m*p.m≤p.work)
    (hused : used≤p.cap) (bitRoom : s.usedBits+2*p.width*(p.cap-used)≤cap)
    (M : ℕ) (res : SplitNaturalResources p M) (hNat : ∀r,s.naturals r≤M) :
    ∃steps≤(p.count+2)*32768*(p.m+1)^3+1024*(p.m+1)^2*(p.width+p.terms+1),
      SplitAllPathsReturn s (runFrom splitProgram A tape s steps) b p used ∧
      (∀r,(runFrom splitProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^64)) ∧
      SplitNormalCounters s (runFrom splitProgram A tape s steps) p used ∧
      SplitDescriptorTrace A tape s p used steps := by
  have room:∀r,r≤p.m→used+p.m*r≤p.cap→s.usedBits+2*p.width*(p.m*r)≤cap:=by
    intro r _ reserved
    have count:p.m*r≤p.cap-used:=by omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _).trans bitRoom
  obtain ⟨steps,cost,result,reset,through,normal⟩:=split_entry_all_paths_bounded A tape s b p used
    hb hm hsmall hdecode hell hem hwb hJ hscaled hpc h storage hsep hBasis hused room M res hNat
  exact ⟨steps,cost,result,reset,through,normal,
    split_descriptor_trace A tape s b p used steps hb hm hsmall hdecode hpc h storage hsep normal bitRoom⟩

#print axioms split_entry_all_paths_bounded_traced
end SchurFormal.LocalSplitVM.RequestFlow
