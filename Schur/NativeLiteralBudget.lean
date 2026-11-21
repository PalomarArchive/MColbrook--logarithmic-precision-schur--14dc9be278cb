module
public import Schur.NativeFinitePrefixBounds
public section
namespace SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem finite_nat_function_bound (m : ℕ) (f : Fin m → ℕ) :
    ∃L,∀i,f i ≤ L := by
  induction m with
  | zero => exact ⟨0,fun i=>Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨L,hL⟩:=ih (fun i=>f i.castSucc)
    refine ⟨max L (f (Fin.last m)),?_⟩
    intro i
    by_cases hi:i.val<m
    · have hh:=hL ⟨i.val,hi⟩
      have heq : Fin.castSucc (⟨i.val,hi⟩ : Fin m)=i := Fin.ext rfl
      rw [heq] at hh
      omega
    · have heq : i=Fin.last m := by apply Fin.ext; dsimp;omega
      rw [heq]
      omega

theorem exists_nativeLiteralBound (P : Program) : ∃L,NativeLiteralBound P L := by
  let f : Fin (P.extraLabels+1) → ℕ :=
    fun pc=>match P.code pc with | .natural _ k _=>k | _=>0
  obtain ⟨L,hL⟩:=finite_nat_function_bound (P.extraLabels+1) f
  refine ⟨L,?_⟩
  intro pc dst k next hc
  simpa only [f,hc] using hL pc

@[expose] noncomputable def nativeLiteralBudget (P : Program) : ℕ :=
  Classical.choose (exists_nativeLiteralBound P)

theorem nativeLiteralBudget_spec (P : Program) :
    NativeLiteralBound P (nativeLiteralBudget P) :=
  Classical.choose_spec (exists_nativeLiteralBound P)

#print axioms finite_nat_function_bound
#print axioms exists_nativeLiteralBound
#print axioms nativeLiteralBudget_spec
end SchurFormal.NativeControl.Compiler
