module
public import Schur.NativeCircuitCompilerSequenceExecution
public import Schur.NativeCircuitCompilerBoundedCall
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {B : ℕ} {f g : (Fin B → ℕ) → Fin B → ℕ}
  {s t : (Fin B → ℕ) → Prop} {cp cq : (Fin B → ℕ) → ℕ}

theorem sequenceProgram_all_naturals_bound (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq)
    (values : Fin B → ℕ) (hSafe : s values ∧ t (f values)) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (u : MachineState (sequenceProgram hB p q)) (hpc : u.pc=0) (hs : u.status=.running)
    (hvalues : ∀i,u.naturals
      (tableRegister (sequenceProgram hB p q) B (sequence_table_fits hB p q) i)=values i)
    (M H1 H2 : ℕ) (hInit : ∀r,u.naturals r ≤ M) (hM1 : M ≤ H1) (h12 : H1 ≤ H2)
    (hpCap : ∀(a : MachineState p.program),a.pc=0 → a.status=.running →
      (∀i,a.naturals (tableRegister p.program B p.tableFits i)=values i) →
      (∀r,a.naturals r ≤ M) →
      ∀k,∀r,(runFrom p.program A tape a k).naturals r ≤ H1)
    (hqCap : ∀(a : MachineState q.program),a.pc=0 → a.status=.running →
      (∀i,a.naturals (tableRegister q.program B q.tableFits i)=f values i) →
      (∀r,a.naturals r ≤ H1) →
      ∀k,∀r,(runFrom q.program A tape a k).naturals r ≤ H2) :
    ∀k,∀r,(runFrom (sequenceProgram hB p q) A tape u k).naturals r ≤ H2 := by
  let P:=sequenceProgram hB p q
  have hp0 : u.pc=(sequenceLeftEmbedding hB p q).labels 0 := by
    rw [sequenceLeft_entry_zero]
    exact hpc
  obtain ⟨a,ha,hp,hpOutside,hpBound⟩:=tableEvaluator_subroutine_call_bounded hB p
    (sequence_table_fits hB p q) (sequenceLeftEmbedding hB p q)
    (fun pc hh=>hh) (sequenceLeft_table hB p q) values hSafe.1 A tape u hp0 hs hvalues
    M H1 hInit hM1 hpCap
  let u1:=runFrom P A tape u a
  let u2 : MachineState P:={u1 with pc:=sequenceRightLabels (B := B) p.program q.program 0}
  have hjumpP : runFrom P A tape u1 1=u2 :=
    sequenceLeft_return_step hB p q A tape u1 hp.pc hp.status
  have hvalues2 : ∀i,u2.naturals
      (tableRegister P B (sequence_table_fits hB p q) i)=f values i := hp.values
  have hInit2 : ∀r,u2.naturals r ≤ H1 := hpBound a le_rfl
  obtain ⟨b,hb,hq,hqOutside,hqBound⟩:=tableEvaluator_subroutine_call_bounded hB q
    (sequence_table_fits hB p q) (sequenceRightEmbedding hB p q)
    (fun pc hh=>hh) (sequenceRight_table hB p q) (f values) hSafe.2
    A tape u2 rfl hp.status hvalues2 H1 H2 hInit2 h12 hqCap
  let u3:=runFrom P A tape u2 b
  let final : MachineState P:={u3 with pc:=sequenceReturn (B := B) p.program q.program}
  have hjumpQ : runFrom P A tape u3 1=final :=
    sequenceRight_return_step hB p q A tape u3 hq.pc hq.status
  have hfirst : runFrom P A tape u (a+1)=u2 := by
    rw [runFrom_add]
    exact hjumpP
  have hsecond : runFrom P A tape u (a+1+b)=u3 := by rw [runFrom_add,hfirst]
  have hfinal : runFrom P A tape u (a+1+b+1)=final := by
    rw [runFrom_add,hsecond]
    exact hjumpQ
  apply runFrom_bound_of_active_return A tape u (a+1+b+1) H2
    (sequenceReturn (B := B) p.program q.program) 0 (sequenceProgram_code_return hB p q)
    (by rw [hfinal])
  intro k hk r
  by_cases hleft:k ≤ a
  · exact (hpBound k hleft r).trans h12
  by_cases hright:k ≤ a+1+b
  · have hstart:a+1 ≤ k := by omega
    have hrun : runFrom P A tape u k=runFrom P A tape u2 (k-(a+1)) := by
      nth_rw 1 [show k=(a+1)+(k-(a+1)) by omega]
      rw [runFrom_add,hfirst]
    rw [hrun]
    exact hqBound (k-(a+1)) (by omega) r
  · have heq:k=a+1+b+1 := by omega
    rw [heq,hfinal]
    exact hqBound b le_rfl r

#print axioms sequenceProgram_all_naturals_bound
end SchurFormal.NativeControl.Compiler
