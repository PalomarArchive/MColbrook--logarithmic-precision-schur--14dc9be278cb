module
public import Schur.NativeExpressionCompilerNodes
public import Schur.NativeExpressionCompilerPrivateCall
public import Schur.NativeSubroutineBounds
public import Schur.NativeCircuit

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

@[expose] def tableRegister (P : Program) (B : ℕ) (hB : B ≤ P.extraNaturals+3)
    (i : Fin B) : Fin (P.extraNaturals+3) := ⟨i.val,by omega⟩

structure TableResult {P : Program} (B : ℕ) (hB : B ≤ P.extraNaturals+3)
    (ret : Fin (P.extraLabels+1)) (s t : MachineState P) (values : Fin B→ℕ) : Prop where
  pc : t.pc=ret
  status : t.status=.running
  values : ∀i,t.naturals (tableRegister P B hB i)=values i
  frame : NaturalFrame s t

structure TableEvaluator (B : ℕ) (transform : (Fin B→ℕ)→Fin B→ℕ)
    (safe : (Fin B→ℕ)→Prop) (bound : (Fin B→ℕ)→ℕ) where
  program : Program
  tableFits : B ≤ program.extraNaturals+3
  returnPC : Fin (program.extraLabels+1)
  returnCode : program.code returnPC=.halt 0
  scalar : ∀pc,ScalarOnly (program.code pc)
  correct : ∀values,safe values→
    ∀{n cap : ℕ}(A : Matrix (Fin n) (Fin n) ℂ)(tape : Fin cap→Bool)
      (s : MachineState program),
      s.pc=0→s.status=.running→
      (∀i,s.naturals (tableRegister program B tableFits i)=values i)→
      ∃steps,steps ≤ bound values∧
        TableResult B tableFits returnPC s (runFrom program A tape s steps) (transform values)

@[expose] def tableBank {a b : ℕ} (B start : ℕ)
    (hB : B ≤ a+3) (hstart : B ≤ start) (hfit : start+(a+3-B) ≤ b+3) :
    Fin (a+3)↪Fin (b+3) where
  toFun i := ⟨if i.val<B then i.val else start+(i.val-B),by
    split_ifs <;> omega⟩
  inj' := by
    intro i j hij
    have heq := congrArg Fin.val hij
    dsimp at heq
    split_ifs at heq <;> apply Fin.ext <;> omega

theorem tableBank_table {a b : ℕ} (B start : ℕ)
    (hB : B ≤ a+3) (hstart : B ≤ start) (hfit : start+(a+3-B) ≤ b+3)
    (i : Fin B) :
    tableBank (a := a) (b := b) B start hB hstart hfit ⟨i.val,by omega⟩=
      ⟨i.val,by omega⟩ := by
  apply Fin.ext
  simp [tableBank,i.isLt]

theorem tableBank_extra_val {a b : ℕ} (B start : ℕ)
    (hB : B ≤ a+3) (hstart : B ≤ start) (hfit : start+(a+3-B) ≤ b+3)
    (i : Fin (a+3)) (hi : B ≤ i.val) :
    (tableBank (a := a) (b := b) B start hB hstart hfit i).val=start+(i.val-B) := by
  simp [tableBank,not_lt.mpr hi]

@[expose] def tableIdentityProgram (B : ℕ) (hB : 3 ≤ B) : Program where
  realRegisters := 0
  extraNaturals := B-3
  extraLabels := 0
  literals := 0
  constants := Fin.elim0
  code _ := .halt 0

@[expose] def tableIdentityEvaluator (B : ℕ) (hB : 3 ≤ B) :
    TableEvaluator B (fun values=>values) (fun _=>True) (fun _=>0) where
  program := tableIdentityProgram B hB
  tableFits := by dsimp [tableIdentityProgram]; omega
  returnPC := 0
  returnCode := rfl
  scalar := by intro pc; trivial
  correct := by
    intro values hsafe n cap A tape s hpc hs hvalues
    exact ⟨0,le_rfl,hpc,hs,hvalues,NaturalFrame.refl s⟩

#print axioms tableBank_table
#print axioms tableBank_extra_val
#print axioms tableIdentityEvaluator
end SchurFormal.NativeControl.Compiler
