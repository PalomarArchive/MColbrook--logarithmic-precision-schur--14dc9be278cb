module
public import Schur.RootInitializationKernel
public import Schur.QRLinkedLiteralBounds
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.RootInitializationVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem root_literal_bound (M:ℕ) (hM:2≤M):NativeLiteralBound rootProgram M:=by
  apply linkedProgram_natural_literal_bound rootShape rootConstants rootFallback [rootDiagonal] M
  · intro pc dst k next hc
    unfold rootFallback at hc
    split at hc <;> cases hc <;> omega
  · intro block hb
    simp only [List.mem_singleton] at hb
    subst block
    exact StridedFillVM.stridedFill_literal_bound M hM

theorem root_prepare_naturals (s:MachineState rootProgram) (b n M:ℕ)
    (hn:s.naturals 32=n) (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hstride:2*(n+1)≤M):
    ∀r,(rootPrepare s b).naturals r≤M:=by
  intro r
  simp only [rootPrepare,Function.update_apply,hn]
  split_ifs <;> first | exact hNat _ | omega

theorem root_tail_naturals (s:MachineState rootProgram) (b cells M:ℕ)
    (hc:s.naturals 35=cells) (hNat:∀r,s.naturals r≤M) (hend:cells+3≤M):
    ∀r,(rootTail s b).naturals r≤M:=by
  intro r
  simp only [rootTail,Function.update_apply,hc]
  split_ifs <;> first | exact hNat _ | omega

theorem root_control_prefix_naturals {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rootProgram) (M steps:ℕ) (hsteps:steps≤17)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M):
    ∀t,t≤steps → ∀r,(runFrom rootProgram A tape s t).naturals r≤M^(2^17):=by
  intro t ht r
  exact runFrom_prefix_naturals_bound A tape s M 17 hM (root_literal_bound M hM) hNat t (by omega) r

theorem root_entry_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rootProgram) (b n basis markers cells M:ℕ)
    (hb:2≤b) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hbase:s.naturals 33=basis) (hm:s.naturals 34=markers)
    (hc:s.naturals 35=cells) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hstride:2*(n+1)≤M) (hend:basis+2*(n+1)*n≤M) (hcell:cells+3≤M):
    (∀r,(runFrom rootProgram A tape s (5*n+28)).naturals r≤M) ∧
      ∀t,t≤5*n+28 → ∀r,(runFrom rootProgram A tape s t).naturals r≤M^(2^17):=by
  let ax:=s.reals 4
  let ay:=s.reals 5
  let p:=rootPrepare s b
  have cp:RootContext p b n basis markers cells ax ay:=
    root_prepare_context s b n basis markers cells ax ay hs hp hn hbase hm hc rfl rfl
  have ep:=root_prepare_steps A tape s b hpc hs hp
  have np:=root_prepare_naturals s b n M hn hM hNat hstride
  have pp:=root_control_prefix_naturals A tape s M 8 (by decide) hM hNat
  have p3:p.naturals 3=n:=by simp [p,rootPrepare,hn]
  have p4:p.naturals 4=basis:=by simp [p,rootPrepare,hbase]
  have p5:p.naturals 5=2*(n+1):=by simp [p,rootPrepare,hn]
  let q:=runFrom rootProgram A tape p (5*n+3)
  have hq:=root_diagonal_call A tape p b n basis markers cells ax ay rfl cp p3 p4 p5
  have cq:RootContext q b n basis markers cells ax ay:=hq.1
  have qpc:q.pc=50:=hq.2.1
  have nq:=linked_strided_fill_natural_bounds rootDiagonalEmbedding (fun _ h=>h)
    A tape p n basis (2*(n+1)) M rfl cp.status p3 p4 p5 hM np hend
  have qp:∀t,t≤5*n+3 → ∀r,(runFrom rootProgram A tape p t).naturals r≤M^(2^17):=by
    intro t ht r
    exact (nq.1 t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have eq:=root_tail_steps A tape q b hb qpc cq.status cq.precision cq.zero cq.one
  have he:runFrom rootProgram A tape s (5*n+28)=rootTail q b:=by
    rw [show 5*n+28=8+((5*n+3)+17) by omega,runFrom_add,ep,runFrom_add,eq]
  refine ⟨?_,?_⟩
  · rw [he]
    exact root_tail_naturals q b cells M cq.cells nq.2 hcell
  · rw [show 5*n+28=8+((5*n+3)+17) by omega]
    exact prefix_naturals_append A tape s p 8 _ _ ep pp
      (prefix_naturals_append A tape p q _ 17 _ rfl qp
        (root_control_prefix_naturals A tape q M 17 (by decide) hM nq.2))

theorem root_all_naturals_bound {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rootProgram) (steps M:ℕ)
    (hpc:(runFrom rootProgram A tape s steps).pc=99)
    (hPrefix:∀t,t≤steps → ∀r,(runFrom rootProgram A tape s t).naturals r≤M):
    ∀t,∀r,(runFrom rootProgram A tape s t).naturals r≤M:=
  runFrom_bound_of_active_return A tape s steps M 99 35 root_code_99 hpc hPrefix

end SchurFormal.RootInitializationVM
