module
public import Schur.CellStore
public import Schur.MatrixMultiplyProgram
public import Schur.ExecutionComposition
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.CellEndpointVM
open SchurFormal.Operational CellStorage NativeControl.Compiler
set_option backward.isDefEq.respectTransparency false

@[expose] def endpointProgram : Program where
  extraLabels := 15
  realRegisters := 1
  extraNaturals := 8
  literals := 1
  constants := fun _ => 0
  code := fun pc => match pc.val with
    | 0 => .natural 8 4 1
    | 1 => .natural 10 1 2
    | 2 => .naturalArithmetic .mul 9 6 8 3
    | 3 => .naturalArithmetic .add 9 9 5 4
    | 4 => .natural 7 0 5
    | 5 => .naturalLess 3 10 6 8
    | 6 => .naturalLess 4 10 11 10
    | 8 => .naturalLess 4 10 12 9
    | 9 => .natural 7 3 13
    | 10 => .natural 7 1 13
    | 11 => .natural 7 0 13
    | 12 => .natural 7 2 13
    | 13 => .naturalArithmetic .add 9 9 7 14
    | 14 => .store 9 0 15
    | _ => .halt 0

instance endpointProgram_realRegisters_neZero : NeZero endpointProgram.realRegisters :=
  ⟨by change (1 : ℕ)≠0; decide⟩

@[expose] noncomputable def endpointAfter (s : MachineState endpointProgram)
    (base leader : ℕ) (horizontal lower : Bool) : MachineState endpointProgram :=
  {s with
    pc := 15
    naturals := Function.update (Function.update (Function.update (Function.update
      s.naturals 8 4) 10 1) 7 (cutField horizontal lower)) 9 (base+4*leader+cutField horizontal lower)
    memory := bisectStoredCell s.memory base leader horizontal lower (s.reals 0)}

set_option maxRecDepth 65536 in
theorem endpoint_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState endpointProgram) (base leader : ℕ) (horizontal lower : Bool)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hh : s.naturals 3=if horizontal then 1 else 0)
    (hl : s.naturals 4=if lower then 1 else 0)
    (hb : s.naturals 5=base) (hn : s.naturals 6=leader) :
    runFrom endpointProgram A tape s 10=endpointAfter s base leader horizontal lower := by
  cases horizontal <;> cases lower <;> apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,endpointProgram,naturalOperation,hpc,hs,hh,hl,hb,hn,
    endpointAfter,bisectStoredCell,cutField,Fin.ext_iff,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  all_goals funext reg; simp [Function.update_apply,Fin.ext_iff,endpointProgram]
  all_goals split_ifs <;> rfl

theorem endpointAfter_frame (s : MachineState endpointProgram) (base leader : ℕ)
    (horizontal lower : Bool) :
    (endpointAfter s base leader horizontal lower).pc=15 ∧
      (endpointAfter s base leader horizontal lower).reals=s.reals ∧
      (endpointAfter s base leader horizontal lower).precision=s.precision ∧
      (endpointAfter s base leader horizontal lower).usedBits=s.usedBits ∧
      (endpointAfter s base leader horizontal lower).status=s.status :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem endpointAfter_naturals_reset (s : MachineState endpointProgram) (base leader M : ℕ)
    (horizontal lower : Bool) (hM : 4 ≤ M) (h : ∀r,s.naturals r ≤ M)
    (hcap : base+4*leader+3 ≤ M) :
    ∀r,(endpointAfter s base leader horizontal lower).naturals r ≤ M := by
  have hf := cutField_lt_four horizontal lower
  intro r
  simp only [endpointAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem endpoint_literal_bound (M : ℕ) (hM : 4 ≤ M) : NativeLiteralBound endpointProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [endpointProgram] at hc <;> cases hc <;> omega

theorem endpoint_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState endpointProgram) (M : ℕ) (hM : 4 ≤ M)
    (hInit : ∀r,s.naturals r ≤ M) :
    ∀t,t ≤ 10 → ∀r,(runFrom endpointProgram A tape s t).naturals r ≤ M^(2^10) :=
  runFrom_prefix_naturals_bound A tape s M 10 (by omega) (endpoint_literal_bound M hM) hInit

theorem endpoint_prefix_avoids_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState endpointProgram) (base leader : ℕ) (horizontal lower : Bool)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hh : s.naturals 3=if horizontal then 1 else 0)
    (hl : s.naturals 4=if lower then 1 else 0)
    (hb : s.naturals 5=base) (hn : s.naturals 6=leader) :
    ∀t,t < 10 → (runFrom endpointProgram A tape s t).pc≠15 := by
  have hActive : (runFrom endpointProgram A tape s 10).status=.running := by
    rw [endpoint_steps A tape s base leader horizontal lower hpc hs hh hl hb hn]
    exact hs
  exact runFrom_prefix_avoids_halt A tape s 10 hActive 15 0 rfl
end SchurFormal.CellEndpointVM
