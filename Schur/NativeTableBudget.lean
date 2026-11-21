module
public import Schur.NativeEvaluatorBudget
public import Schur.NativeCircuitCompilerNodeBounds
public import Schur.NativeCircuitCompilerSequenceBounds
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

structure TableEvaluatorBudget {B : ℕ}
    {transform : (Fin B → ℕ) → Fin B → ℕ}
    {safe : (Fin B → ℕ) → Prop} {cost : (Fin B → ℕ) → ℕ}
    (ev : TableEvaluator B transform safe cost) where
  growth : (Fin B → ℕ) → ℕ → ℕ
  lower : ∀values M,M ≤ growth values M
  cap : ∀values,safe values →
    ∀{n cap : ℕ}(A : Matrix (Fin n) (Fin n) ℂ)(tape : Fin cap → Bool)
      (s : MachineState ev.program),
      s.pc=0 → s.status=.running →
      (∀i,s.naturals (tableRegister ev.program B ev.tableFits i)=values i) →
      ∀M,(∀r,s.naturals r ≤ M) →
        ∀t,∀r,(runFrom ev.program A tape s t).naturals r ≤ growth values M

@[expose] noncomputable def tableIdentityBudget (B : ℕ) (hB : 3 ≤ B) :
    TableEvaluatorBudget (tableIdentityEvaluator B hB) where
  growth:=fun _ M=>M
  lower:=by intro values M;exact le_rfl
  cap:=by
    intro values hSafe n cap A tape s hpc hs hvalues M hM t r
    have hc : (tableIdentityEvaluator B hB).program.code s.pc=.halt 0 := rfl
    rw [congrFun (runFrom_halt_naturals A tape s 0 hc t) r]
    exact hM r

@[expose] noncomputable def nodeBudgetBase
    {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {cost : (Fin 3 → ℕ) → ℕ}
    (B : ℕ) (ev : Evaluator value safe cost) (sources : Fin 3 → Fin B) (dst : Fin B)
    (M : ℕ) : ℕ :=
  staticBudgetBase (nodeProgram B ev sources dst) M

@[expose] noncomputable def nodeTableBudget
    {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {cost : (Fin 3 → ℕ) → ℕ}
    (B : ℕ) (hB : 3 ≤ B) (ev : Evaluator value safe cost)
    (sources : Fin 3 → Fin B) (dst : Fin B) (hdst : 3 ≤ dst.val)
    (cert : EvaluatorBudget ev) (hev : ∀pc,NativeOnly (ev.program.code pc)) :
    TableEvaluatorBudget (nodeTableEvaluator B hB ev sources dst hdst) where
  growth:=fun values M=>
    let D:=nodeBudgetBase B ev sources dst M
    (max (D^16) (cert.growth (fun i=>values (sources i)) (D^16)))^4
  lower:=by
    intro values M
    let D:=nodeBudgetBase B ev sources dst M
    have hMD : M ≤ D := by dsimp [D,nodeBudgetBase,staticBudgetBase];omega
    have hDpow : D ≤ D^16 := Nat.le_self_pow (by decide : 16 ≠ 0) D
    have hmax : D^16 ≤ max (D^16) (cert.growth (fun i=>values (sources i)) (D^16)) := by omega
    exact ((hMD.trans hDpow).trans hmax).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  cap:=by
    intro values hSafe n cap A tape s hpc hs hvalues M hM
    let D:=nodeBudgetBase B ev sources dst M
    let H:=max (D^16) (cert.growth (fun i=>values (sources i)) (D^16))
    have hMD : M ≤ D := by dsimp [D,nodeBudgetBase,staticBudgetBase];omega
    apply nodeProgram_all_naturals_bound B hB ev sources dst hdst
      (fun i=>values (sources i)) hSafe hev A tape s hpc hs (fun i=>hvalues (sources i)) D H
    · dsimp [D,nodeBudgetBase,staticBudgetBase]
      omega
    · intro pc v k next hc
      have h:=nativeLiteralBudget_spec (nodeProgram B ev sources dst) pc v k next hc
      dsimp [D,nodeBudgetBase,staticBudgetBase]
      omega
    · exact fun r=>(hM r).trans hMD
    · dsimp [H]
      omega
    · intro u hu hs huvalues huM t r
      exact (cert.cap (fun i=>values (sources i)) hSafe A tape u hu hs huvalues _ huM t r).trans
        (by dsimp [H];omega)

@[expose] noncomputable def sequenceEvaluatorBudget {B : ℕ} (hB : 3 ≤ B)
    {f g : (Fin B → ℕ) → Fin B → ℕ} {s t : (Fin B → ℕ) → Prop}
    {cp cq : (Fin B → ℕ) → ℕ}
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq)
    (certP : TableEvaluatorBudget p) (certQ : TableEvaluatorBudget q) :
    TableEvaluatorBudget (sequenceEvaluator hB p q) where
  growth:=fun values M=>certQ.growth (f values) (certP.growth values M)
  lower:=by
    intro values M
    exact (certP.lower values M).trans (certQ.lower (f values) _)
  cap:=by
    intro values hSafe n cap A tape u hpc hs hvalues M hM
    exact sequenceProgram_all_naturals_bound hB p q values hSafe A tape u hpc hs hvalues
      M (certP.growth values M) (certQ.growth (f values) (certP.growth values M))
      hM (certP.lower values M) (certQ.lower (f values) _)
      (fun a hpc hs hvalues hM=>certP.cap values hSafe.1 A tape a hpc hs hvalues M hM)
      (fun a hpc hs hvalues hM=>certQ.cap (f values) hSafe.2 A tape a hpc hs hvalues _ hM)

#print axioms tableIdentityBudget
#print axioms nodeTableBudget
#print axioms sequenceEvaluatorBudget
end SchurFormal.NativeControl.Compiler
