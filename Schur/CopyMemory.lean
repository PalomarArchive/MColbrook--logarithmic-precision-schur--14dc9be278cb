module
public import Schur.CopyProgram
public section
namespace SchurFormal.CopyVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

@[expose] def sourceAddress (c : Config) (i j : ℕ) : ℕ :=
  MultiplyVM.address c.source c.sourceStride (c.sourceRow+i) (c.sourceCol+j)
@[expose] def targetAddress (c : Config) (i j : ℕ) : ℕ :=
  MultiplyVM.address c.target c.targetStride (c.targetRow+i) (c.targetCol+j)

@[expose] def Separated (c : Config) : Prop :=
  ∀ i,i < c.rows → ∀ j,j < c.cols → ∀ u,u < c.rows → ∀ v,v < c.cols →
    ∀ e f : Fin 2,sourceAddress c u v+e.val≠targetAddress c i j+f.val

theorem entryAfter_memory_outside (s : MachineState copyProgram) (c : Config) (i j addr : ℕ)
    (hre : addr≠targetAddress c i j) (him : addr≠targetAddress c i j+1) :
    (cfgEntryAfter s c i j).memory addr=s.memory addr := by
  dsimp only [targetAddress] at hre him
  simp [cfgEntryAfter,entryAfter,Function.update_apply,hre,him]

theorem entryAfter_target_component (s : MachineState copyProgram) (c : Config)
    (i j : ℕ) (e : Fin 2) :
    (cfgEntryAfter s c i j).memory (targetAddress c i j+e.val)=
      s.memory (sourceAddress c i j+e.val) := by
  fin_cases e <;>
    simp [cfgEntryAfter,entryAfter,targetAddress,sourceAddress,Function.update_apply]

theorem entryAfter_source_component (s : MachineState copyProgram) (c : Config)
    (i j u v : ℕ) (e : Fin 2) (hi : i < c.rows) (hj : j < c.cols)
    (hu : u < c.rows) (hv : v < c.cols) (hsep : Separated c) :
    (cfgEntryAfter s c i j).memory (sourceAddress c u v+e.val)=s.memory (sourceAddress c u v+e.val) := by
  apply entryAfter_memory_outside
  · simpa only [Fin.val_zero,Nat.add_zero] using hsep i hi j hj u hu v hv e 0
  · simpa only [Fin.val_one] using hsep i hi j hj u hu v hv e 1

theorem entryAfter_other_target_component (s : MachineState copyProgram) (c : Config)
    (i j u v : ℕ) (e : Fin 2) (hj : j < c.cols) (hv : v < c.cols)
    (hstride : c.targetCol+c.cols ≤ c.targetStride) (hne : (u,v)≠(i,j)) :
    (cfgEntryAfter s c i j).memory (targetAddress c u v+e.val)=s.memory (targetAddress c u v+e.val) := by
  have hsep (f : Fin 2)
      (heq : targetAddress c u v+e.val=targetAddress c i j+f.val) : False := by
    obtain ⟨hrow,hcol,hee⟩ := MultiplyVM.address_component_injective
      (show c.targetCol+v < c.targetStride by omega)
      (show c.targetCol+j < c.targetStride by omega) e.isLt f.isLt heq
    have hui : u=i := by omega
    have hvj : v=j := by omega
    exact hne (by simp [hui,hvj])
  apply entryAfter_memory_outside
  · intro heq
    apply hsep 0
    simpa only [Fin.val_zero,Nat.add_zero] using heq
  · intro heq
    apply hsep 1
    simpa only [Fin.val_one] using heq

@[expose] def SourceStable (c : Config) (initial current : ℕ→BinaryFloat) : Prop :=
  ∀ u,u < c.rows → ∀ v,v < c.cols → ∀ e : Fin 2,
    current (sourceAddress c u v+e.val)=initial (sourceAddress c u v+e.val)

@[expose] def CopiedPrefix (c : Config) (initial current : ℕ→BinaryFloat) (i j : ℕ) : Prop :=
  ∀ u,u < c.rows → ∀ v,v < c.cols → ∀ e : Fin 2,
    u < i ∨ (u=i ∧ v < j) →
      current (targetAddress c u v+e.val)=initial (sourceAddress c u v+e.val)

theorem entryAfter_ledger (s : MachineState copyProgram) (c : Config)
    (initial : ℕ→BinaryFloat) (i j : ℕ) (hi : i < c.rows) (hj : j < c.cols)
    (hsep : Separated c) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hSource : SourceStable c initial s.memory) (hPrefix : CopiedPrefix c initial s.memory i j) :
    SourceStable c initial (cfgEntryAfter s c i j).memory ∧
      CopiedPrefix c initial (cfgEntryAfter s c i j).memory i (j+1) := by
  constructor
  · intro u hu v hv e
    rw [entryAfter_source_component s c i j u v e hi hj hu hv hsep]
    exact hSource u hu v hv e
  · intro u hu v hv e hdone
    by_cases he : (u,v)=(i,j)
    · have hui : u=i := congrArg Prod.fst he
      have hvj : v=j := congrArg Prod.snd he
      subst u
      subst v
      rw [entryAfter_target_component]
      exact hSource i hi j hj e
    · rw [entryAfter_other_target_component s c i j u v e hj hv hstride he]
      apply hPrefix u hu v hv e
      have hcoords : ¬(u=i ∧ v=j) := by intro hh; exact he (by simp [hh.1,hh.2])
      omega
end SchurFormal.CopyVM

namespace SchurFormal.CopyVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

theorem columnsAfter_ledger (s : MachineState copyProgram) (c : Config)
    (initial : ℕ→BinaryFloat) (i j k : ℕ) (hi : i < c.rows) (hj : j+k ≤ c.cols)
    (hsep : Separated c) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hSource : SourceStable c initial s.memory) (hPrefix : CopiedPrefix c initial s.memory i j) :
    SourceStable c initial (columnsAfter s c i j k).memory ∧
      CopiedPrefix c initial (columnsAfter s c i j k).memory i (j+k) := by
  induction k generalizing s j with
  | zero => exact ⟨hSource,by simpa only [columnsAfter,Nat.add_zero] using hPrefix⟩
  | succ k ih =>
    have ht := entryAfter_ledger s c initial i j hi (by omega) hsep hstride hSource hPrefix
    have hh := ih (cfgEntryAfter s c i j) (j+1) (by omega) ht.1 ht.2
    simpa only [columnsAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem rowAfter_ledger (s : MachineState copyProgram) (c : Config) (initial : ℕ→BinaryFloat)
    (i : ℕ) (hi : i < c.rows) (hsep : Separated c)
    (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hSource : SourceStable c initial s.memory) (hPrefix : CopiedPrefix c initial s.memory i 0) :
    SourceStable c initial (rowAfter s c i).memory ∧
      CopiedPrefix c initial (rowAfter s c i).memory (i+1) 0 := by
  have ht := columnsAfter_ledger (rowStartAfter s) c initial i 0 c.cols hi (by omega)
    hsep hstride hSource hPrefix
  refine ⟨ht.1,?_⟩
  intro u hu v hv e hdone
  exact ht.2 u hu v hv e (by omega)

theorem rowsAfter_ledger (s : MachineState copyProgram) (c : Config)
    (initial : ℕ→BinaryFloat) (i k : ℕ) (hi : i+k ≤ c.rows)
    (hsep : Separated c) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hSource : SourceStable c initial s.memory) (hPrefix : CopiedPrefix c initial s.memory i 0) :
    SourceStable c initial (rowsAfter s c i k).memory ∧
      CopiedPrefix c initial (rowsAfter s c i k).memory (i+k) 0 := by
  induction k generalizing s i with
  | zero => exact ⟨hSource,by simpa only [rowsAfter,Nat.add_zero] using hPrefix⟩
  | succ k ih =>
    have ht := rowAfter_ledger s c initial i (by omega) hsep hstride hSource hPrefix
    have hh := ih (rowAfter s c i) (i+1) (by omega) ht.1 ht.2
    simpa only [rowsAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem copyAfter_target_component (s : MachineState copyProgram) (c : Config)
    (hsep : Separated c) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (i j : ℕ) (hi : i < c.rows) (hj : j < c.cols) (e : Fin 2) :
    (copyAfter s c).memory (targetAddress c i j+e.val)=s.memory (sourceAddress c i j+e.val) := by
  have hs : SourceStable c s.memory (setupAfter s).memory := by intro u hu v hv e; rfl
  have hp : CopiedPrefix c s.memory (setupAfter s).memory 0 0 := by
    intro u hu v hv e hdone
    omega
  have ht := rowsAfter_ledger (setupAfter s) c s.memory 0 c.rows (by omega) hsep hstride hs hp
  exact ht.2 i hi j hj e (Or.inl (by simpa only [Nat.zero_add] using hi))

theorem copyAfter_source_component (s : MachineState copyProgram) (c : Config)
    (hsep : Separated c) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (i j : ℕ) (hi : i < c.rows) (hj : j < c.cols) (e : Fin 2) :
    (copyAfter s c).memory (sourceAddress c i j+e.val)=s.memory (sourceAddress c i j+e.val) := by
  have hs : SourceStable c s.memory (setupAfter s).memory := by intro u hu v hv e; rfl
  have hp : CopiedPrefix c s.memory (setupAfter s).memory 0 0 := by
    intro u hu v hv e hdone
    omega
  have ht := rowsAfter_ledger (setupAfter s) c s.memory 0 c.rows (by omega) hsep hstride hs hp
  exact ht.1 i hi j hj e

theorem copy_program_component {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (h : Inputs s c) (hpc : s.pc=0)
    (hsep : Separated c) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (i j : ℕ) (hi : i < c.rows) (hj : j < c.cols) (e : Fin 2) :
    (runFrom copyProgram A tape s ((20*c.cols+4)*c.rows+5)).memory (targetAddress c i j+e.val)=
      s.memory (sourceAddress c i j+e.val) := by
  rw [copy_steps A tape s c h hpc]
  exact copyAfter_target_component s c hsep hstride i j hi hj e

theorem copy_program_matrix {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (h : Inputs s c) (hpc : s.pc=0)
    (hsep : Separated c) (hstride : c.targetCol+c.cols ≤ c.targetStride) :
    ∀ i : Fin c.rows,∀ j : Fin c.cols,
      MultiplyVM.memoryComplex (runFrom copyProgram A tape s ((20*c.cols+4)*c.rows+5)).memory
        c.target c.targetStride (c.targetRow+i.val) (c.targetCol+j.val)=
      MultiplyVM.memoryComplex s.memory c.source c.sourceStride (c.sourceRow+i.val) (c.sourceCol+j.val) := by
  intro i j
  have hre := copy_program_component A tape s c h hpc hsep hstride i.val j.val i.isLt j.isLt 0
  have him := copy_program_component A tape s c h hpc hsep hstride i.val j.val i.isLt j.isLt 1
  apply Complex.ext
  · exact congrArg realValue (by simpa only [targetAddress,sourceAddress,Fin.val_zero,Nat.add_zero] using hre)
  · exact congrArg realValue (by simpa only [targetAddress,sourceAddress,Fin.val_one] using him)
end SchurFormal.CopyVM

namespace SchurFormal.CopyVM
set_option backward.isDefEq.respectTransparency false

theorem sourceAddress_lt_end (c : Config) (i j : ℕ) (e : Fin 2)
    (hi : i < c.rows) (hj : j < c.cols)
    (hstride : c.sourceCol+c.cols ≤ c.sourceStride) :
    sourceAddress c i j+e.val < c.source+2*c.sourceStride*(c.sourceRow+c.rows) := by
  have hRow := Nat.mul_le_mul_left c.sourceStride
    (show c.sourceRow+i+1 ≤ c.sourceRow+c.rows by omega)
  rw [Nat.mul_add,Nat.mul_one] at hRow
  have hCol : c.sourceCol+j < c.sourceStride := by omega
  have hFlat : c.sourceStride*(c.sourceRow+i)+(c.sourceCol+j) <
      c.sourceStride*(c.sourceRow+c.rows) := by omega
  have hTotal : 2*c.sourceStride*(c.sourceRow+c.rows)=2*(c.sourceStride*(c.sourceRow+c.rows)) := by ring
  rw [hTotal]
  change (c.sourceStride*(c.sourceRow+i)+(c.sourceCol+j))*2+c.source+e.val < _
  have he := e.isLt
  omega

theorem separated_of_source_before_target (c : Config)
    (hstride : c.sourceCol+c.cols ≤ c.sourceStride)
    (hsep : c.source+2*c.sourceStride*(c.sourceRow+c.rows) ≤ c.target) : Separated c := by
  intro i hi j hj u hu v hv e f
  have hsrc := sourceAddress_lt_end c u v e hu hv hstride
  have hdst : c.target ≤ targetAddress c i j+f.val := by
    dsimp [targetAddress,MultiplyVM.address]
    omega
  omega
end SchurFormal.CopyVM
