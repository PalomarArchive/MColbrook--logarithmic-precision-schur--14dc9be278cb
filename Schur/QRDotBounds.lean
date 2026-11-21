module
public import Schur.QRDotExecution
public import Schur.MatrixMultiplyDotBounds
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.QRDotVM
open Operational NativeControl.Compiler MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem dot_literal_bound (M : ℕ) (hM:2≤M) : NativeLiteralBound dotProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [dotProgram,multiplyProgram] at hc <;> cases hc <;> omega

theorem dot_initialize_naturals (s : MachineState dotProgram) (b M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(dotInitialize s b).naturals r≤M := by
  intro r
  simp only [dotInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem dot_entry_natural_bounds {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState dotProgram) (b m a c M : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 0=m) (ha:s.naturals 3=a) (hc:s.naturals 4=c)
    (hmpos:1≤m) (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:c+2*m*m≤M) :
    (∀r,(runFrom dotProgram A tape s (24*m+9)).naturals r≤M) ∧
    ∀t,t≤24*m+9 → ∀r,(runFrom dotProgram A tape s t).naturals r≤M^(2^24) := by
  let p:=dotInitialize s b
  let u:=projectState dotBodyEmbedding.toRegisterEmbedding 10 p
  have hPNat:=dot_initialize_naturals s b M hM hNat
  have huNat:∀r,u.naturals r≤M:=hPNat
  have hmM:m≤M:=by rw [←hm];exact hNat 0
  have hr:DotReady u b m a c 0 0 m:=dot_initial_source_ready s b m a c hs hp hm ha hc
  let z:=dotAfter b m a c 0 0 u m
  have hZNat:=dotAfter_sharp_naturals u b m a c 0 0 m M huNat hmM le_rfl (by omega) hend
  have hReturn:=source_dot_return_steps A tape u b m a c 0 0 m hr
  have hInit:=dot_initialize_steps A tape s b hpc hs hp
  have hrel:StateRelation dotBodyEmbedding.toRegisterEmbedding u p:=
    projectState_relation _ 10 p rfl
  have hsim:=runFrom_subroutine dotBodyEmbedding A tape u p hrel (24*m+1)
    (fun t ht _=>source_dot_full_prefix A tape u b m a c 0 0 m hr t ht)
  have hEndNat:∀r,(runFrom dotProgram A tape p (24*m+1)).naturals r≤M:=by
    intro r
    have hN:=hsim.2.2.1 r
    change (runFrom dotProgram A tape p (24*m+1)).naturals r=
      (runFrom multiplyProgram A tape u (24*m+1)).naturals r at hN
    rw [hN,hReturn]
    exact hZNat r
  have hSourcePrefix:∀t,t≤24*m+1 → ∀r,
      (runFrom multiplyProgram A tape u t).naturals r≤M^(2^24):=by
    intro t ht r
    by_cases hloop:t≤24*m
    · exact dot_prefix_naturals A tape u b m a c 0 0 m M hr hM huNat hmM le_rfl
        (by omega) hend t hloop r
    · have he:t=24*m+1:=by omega
      rw [he,hReturn]
      exact (hZNat r).trans (Nat.le_self_pow (by decide) M)
  have hBodyPrefix:∀t,t≤24*m+1 → ∀r,
      (runFrom dotProgram A tape p t).naturals r≤M^(2^24):=by
    intro t ht r
    have hsimt:=runFrom_subroutine dotBodyEmbedding A tape u p hrel t
      (fun i hi _=>source_dot_full_prefix A tape u b m a c 0 0 m hr i (by omega))
    exact (hsimt.2.2.1 r).trans_le (hSourcePrefix t ht r)
  constructor
  · rw [show 24*m+9=8+(24*m+1) by omega,Operational.runFrom_add,hInit]
    exact hEndNat
  · have hFirst:∀t,t≤8 → ∀r,(runFrom dotProgram A tape s t).naturals r≤M^(2^24):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 8 hM
        (dot_literal_bound M hM) hNat t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    have hAll:=prefix_naturals_append A tape s p 8 (24*m+1) (M^(2^24))
      hInit hFirst hBodyPrefix
    simpa only [show 8+(24*m+1)=24*m+9 by omega] using hAll

theorem dot_all_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState dotProgram) (b m a c M : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 0=m) (ha:s.naturals 3=a) (hc:s.naturals 4=c)
    (hmpos:1≤m) (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:c+2*m*m≤M) :
    ∀t,∀r,(runFrom dotProgram A tape s t).naturals r≤M^(2^24) := by
  have h:=dot_entry_natural_bounds A tape s b m a c M hpc hs hp hm ha hc hmpos hM hNat hend
  have hRet:=dot_evaluate_entry A tape s b m a c hpc hs hp hm ha hc
  exact runFrom_bound_of_active_return A tape s (24*m+9) (M^(2^24)) 60 0 rfl hRet.1 h.2

end SchurFormal.QRDotVM

