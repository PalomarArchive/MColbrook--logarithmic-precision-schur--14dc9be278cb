module

public import Schur.Model
public import Schur.MachineSafety

/-! Relocation of concrete finite code into larger register and label banks.
The simulation is operational. It does not assume numerical correctness of
a kernel or supply the general Schur program. -/

public section

namespace SchurFormal.Operational

@[expose] def renameInstruction {R N L K R' N' L' K' : ℕ}
    (r : Fin R ↪ Fin R') (v : Fin N ↪ Fin N')
    (l : Fin L ↪ Fin L') (c : Fin K ↪ Fin K') :
    Instruction R N L K → Instruction R' N' L' K'
  | .literal dst k next => .literal (r dst) (c k) (l next)
  | .copy dst src next => .copy (r dst) (r src) (l next)
  | .arithmetic op dst x y next => .arithmetic op (r dst) (r x) (r y) (l next)
  | .squareRoot dst src next => .squareRoot (r dst) (r src) (l next)
  | .less x y yes no => .less (r x) (r y) (l yes) (l no)
  | .equal x y yes no => .equal (r x) (r y) (l yes) (l no)
  | .natural dst k next => .natural (v dst) k (l next)
  | .naturalArithmetic op dst x y next => .naturalArithmetic op (v dst) (v x) (v y) (l next)
  | .naturalLess x y yes no => .naturalLess (v x) (v y) (l yes) (l no)
  | .naturalEqual x y yes no => .naturalEqual (v x) (v y) (l yes) (l no)
  | .castNatural dst src next => .castNatural (r dst) (v src) (l next)
  | .selectPrecision src next => .selectPrecision (v src) (l next)
  | .matrixInput dst address next => .matrixInput (r dst) (v address) (l next)
  | .load dst address next => .load (r dst) (v address) (l next)
  | .store address src next => .store (v address) (r src) (l next)
  | .randomBit yes no => .randomBit (l yes) (l no)
  | .jump next => .jump (l next)
  | .halt base => .halt (v base)

structure RegisterEmbedding (P Q : Program) where
  reals : Fin P.realRegisters ↪ Fin Q.realRegisters
  naturals : Fin (P.extraNaturals + 3) ↪ Fin (Q.extraNaturals + 3)
  labels : Fin (P.extraLabels + 1) ↪ Fin (Q.extraLabels + 1)
  literals : Fin P.literals ↪ Fin Q.literals
  constants : ∀ i, Q.constants (literals i) = P.constants i

structure CodeEmbedding (P Q : Program) extends RegisterEmbedding P Q where
  code : ∀ pc, Q.code (labels pc) =
    renameInstruction reals naturals labels literals (P.code pc)

@[expose] def StateRelation {P Q : Program} (e : RegisterEmbedding P Q)
    (s : MachineState P) (t : MachineState Q) : Prop :=
  t.pc = e.labels s.pc ∧
  (∀ i, t.reals (e.reals i) = s.reals i) ∧
  (∀ i, t.naturals (e.naturals i) = s.naturals i) ∧
  t.memory = s.memory ∧ t.precision = s.precision ∧
  t.usedBits = s.usedBits ∧ t.status = s.status

theorem transition_refines_instruction {P Q : Program} (e : RegisterEmbedding P Q)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (t : MachineState Q) (h : StateRelation e s t)
    (hcode : s.status = .running → Q.code (e.labels s.pc) =
      renameInstruction e.reals e.naturals e.labels e.literals (P.code s.pc)) :
    StateRelation e (transition P A tape s) (transition Q A tape t) := by
  classical
  rcases h with ⟨hpc, hr, hv, hm, hp, hb, hs⟩
  have hre : ∀ i j, e.reals i = e.reals j ↔ i = j := fun _ _ => e.reals.injective.eq_iff
  have hve : ∀ i j, e.naturals i = e.naturals j ↔ i = j := fun _ _ => e.naturals.injective.eq_iff
  cases hstatus : s.status with
  | fault =>
    simpa only [transition, hstatus, hs] using
      (show StateRelation e s t from ⟨hpc, hr, hv, hm, hp, hb, hs⟩)
  | halted base =>
    simpa only [transition, hstatus, hs] using
      (show StateRelation e s t from ⟨hpc, hr, hv, hm, hp, hb, hs⟩)
  | running =>
    have hc := hcode hstatus
    cases hi : P.code s.pc <;>
      simp only [transition, hstatus, hs, hpc, hc, hi, renameInstruction,
        hr, hv, hm, hp, hb, e.constants] <;>
      (repeat' split) <;>
      simp_all [StateRelation, Function.update_apply]

theorem transition_embeds {P Q : Program} (e : CodeEmbedding P Q)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (t : MachineState Q) (h : StateRelation e.toRegisterEmbedding s t) :
    StateRelation e.toRegisterEmbedding (transition P A tape s) (transition Q A tape t) :=
  transition_refines_instruction e.toRegisterEmbedding A tape s t h (fun _ => e.code s.pc)

@[expose] noncomputable def runFrom {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) : ℕ → MachineState P
  | 0 => s
  | k + 1 => transition P A tape (runFrom P A tape s k)

theorem runFrom_embeds {P Q : Program} (e : CodeEmbedding P Q)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (t : MachineState Q)
    (h : StateRelation e.toRegisterEmbedding s t) (k : ℕ) :
    StateRelation e.toRegisterEmbedding (runFrom P A tape s k) (runFrom Q A tape t k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact transition_embeds e A tape _ _ ih

theorem instructionCost_embeds {P Q : Program} (e : RegisterEmbedding P Q)
    (s : MachineState P) (t : MachineState Q) (h : StateRelation e s t) :
    instructionCost t = instructionCost s := by
  simp only [instructionCost, h.2.2.2.2.2.2]

structure SubroutineEmbedding (P Q : Program) extends RegisterEmbedding P Q where
  active : Fin (P.extraLabels + 1) → Prop
  code : ∀ pc, active pc → Q.code (labels pc) =
    renameInstruction reals naturals labels literals (P.code pc)

theorem runFrom_subroutine {P Q : Program} (e : SubroutineEmbedding P Q)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (t : MachineState Q)
    (h : StateRelation e.toRegisterEmbedding s t) (k : ℕ)
    (hactive : ∀ j, j < k → (runFrom P A tape s j).status = .running →
      e.active (runFrom P A tape s j).pc) :
    StateRelation e.toRegisterEmbedding (runFrom P A tape s k) (runFrom Q A tape t k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hprefix : ∀ j, j < k → (runFrom P A tape s j).status = .running →
        e.active (runFrom P A tape s j).pc := fun j hj => hactive j (by omega)
    exact transition_refines_instruction e.toRegisterEmbedding A tape _ _ (ih hprefix)
      (fun hrunning => e.code _ (hactive k (by omega) hrunning))

@[expose] noncomputable def runCostFrom {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, instructionCost (runFrom P A tape s j)

theorem subroutine_cost_eq {P Q : Program} (e : SubroutineEmbedding P Q)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (t : MachineState Q)
    (h : StateRelation e.toRegisterEmbedding s t) (k : ℕ)
    (hactive : ∀ j, j < k → (runFrom P A tape s j).status = .running →
      e.active (runFrom P A tape s j).pc) :
    runCostFrom Q A tape t k = runCostFrom P A tape s k := by
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j < k := Finset.mem_range.mp hj
  apply instructionCost_embeds e.toRegisterEmbedding
  exact runFrom_subroutine e A tape s t h j
    (fun i hi => hactive i (by omega))

end SchurFormal.Operational
