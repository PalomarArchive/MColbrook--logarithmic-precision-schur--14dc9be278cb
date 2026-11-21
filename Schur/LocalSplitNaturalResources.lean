module
public import Schur.LocalSplitContext
public import Schur.NativeLiteralBudget
public import Schur.SamplerMatrixPhaseBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false

@[expose] noncomputable def splitNativeLiteralBudget : ℕ :=
  nativeLiteralBudget splitProgram+nativeLiteralBudget SamplerMatrixVM.matrixProgram+
  nativeLiteralBudget SamplerEntryVM.cachedEntryProgram+nativeLiteralBudget SamplerWordPairVM.pairProgram+
  nativeLiteralBudget SamplerBinadeVM.binadeProgram+nativeLiteralBudget SamplerLogVM.logProgram+
  nativeLiteralBudget SamplerTrigVM.trigProgram+32

theorem split_native_literal_bound (M:ℕ) (h:splitNativeLiteralBudget≤M) : NativeLiteralBound splitProgram M := by
  intro pc dst k next hc
  have hk:=nativeLiteralBudget_spec splitProgram pc dst k next hc
  dsimp [splitNativeLiteralBudget] at h
  omega

theorem split_matrix_natural_resources (M width J:ℕ) (h:splitNativeLiteralBudget≤M)
    (hWord:6*2^width≤M) (hSeries:(2*J+4)^2≤M) : SamplerMatrixVM.MatrixNaturalResources M width J := by
  have hM : 2≤M:=by dsimp [splitNativeLiteralBudget] at h;omega
  refine ⟨hM,hWord,hSeries,?_,?_,?_,?_,?_,?_⟩
  · intro pc dst k next hc
    have hk:=nativeLiteralBudget_spec SamplerMatrixVM.matrixProgram pc dst k next hc
    dsimp [splitNativeLiteralBudget] at h;omega
  · intro pc dst k next hc
    have hk:=nativeLiteralBudget_spec SamplerEntryVM.cachedEntryProgram pc dst k next hc
    dsimp [splitNativeLiteralBudget] at h;omega
  · intro pc dst k next hc
    have hk:=nativeLiteralBudget_spec SamplerWordPairVM.pairProgram pc dst k next hc
    dsimp [splitNativeLiteralBudget] at h;omega
  · intro pc dst k next hc
    have hk:=nativeLiteralBudget_spec SamplerBinadeVM.binadeProgram pc dst k next hc
    dsimp [splitNativeLiteralBudget] at h;omega
  · intro pc dst k next hc
    have hk:=nativeLiteralBudget_spec SamplerLogVM.logProgram pc dst k next hc
    dsimp [splitNativeLiteralBudget] at h;omega
  · dsimp [splitNativeLiteralBudget] at h;omega

structure SplitNaturalResources (p:SplitData) (M:ℕ) : Prop where
  literals : splitNativeLiteralBudget≤M
  heap : LocalSplitWorkspace.envelope p.work p.m≤M
  reserve : p.cap+p.m*p.m≤M
  words : 6*2^p.width≤M
  series : (2*p.terms+4)^2≤M

theorem SplitNaturalResources.two {p:SplitData} {M:ℕ} (res:SplitNaturalResources p M) : 2≤M := by
  have h:=res.literals
  dsimp [splitNativeLiteralBudget] at h
  omega

theorem split_fixed_prefix {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (M steps:ℕ) (hLiteral:splitNativeLiteralBudget≤M)
    (hNat:∀r,s.naturals r≤M) (hsteps:steps≤64) :
    ∀u,u≤steps→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^64) := by
  have hM : 2≤M:=by dsimp [splitNativeLiteralBudget] at hLiteral;omega
  intro u hu r
  exact runFrom_prefix_naturals_bound A tape s M 64 hM (split_native_literal_bound M hLiteral) hNat
    u (hu.trans hsteps) r

#print axioms split_native_literal_bound
#print axioms split_matrix_natural_resources
#print axioms SplitNaturalResources.two
#print axioms split_fixed_prefix
end SchurFormal.LocalSplitVM
