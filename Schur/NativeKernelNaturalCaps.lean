module
public import Schur.NativeReturnBounds
public import Schur.NativeExpressionCompilerKernelExecution
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {bound : (Fin 3 → ℕ) → ℕ}

@[expose] def KernelNatCap (K : NativeKernel value safe bound) (budget : (Fin 3 → ℕ) → ℕ) : Prop :=
  ∀args,safe args →
    ∀{n cap : ℕ}(A : Matrix (Fin n) (Fin n) ℂ)(tape : Fin cap → Bool)
      (s : MachineState K.program),
      s.pc=0 → s.status=.running →
      (∀i,s.naturals (K.arguments i)=args i) →
      s.naturals K.baseRegister=K.baseValue →
      ∀M,(∀r,s.naturals r ≤ M) → budget args ≤ M →
        ∀t,∀r,(runFrom K.program A tape s t).naturals r ≤ M

theorem powerTwoKernel_natCap :
    KernelNatCap powerTwoKernel (fun args=>args 0+2+2^(args 0)) := by
  intro args hsafe n cap A tape s hpc hs hargs hbase M hM hbudget
  exact power_entry_all_naturals_bound A tape s (args 0) M hpc hs (hargs 0) hM hbudget

theorem ceilingSqrtKernel_natCap :
    KernelNatCap ceilingSqrtKernel (fun args=>(args 0+2)^2) := by
  intro args hsafe n cap A tape s hpc hs hargs hbase M hM hbudget
  intro t
  exact NativeSqrt.sqrt_entry_prefix_nat_bound A tape s (args 0) M t
    hpc hs (hargs 0) hM hbudget

theorem rootExponentKernel_natCap (k : ℕ) :
    KernelNatCap (rootExponentKernel k) (fun args=>2^k*args 0*(args 1+1)) := by
  intro args hsafe n cap A tape s hpc hs hargs hbase M hM hbudget
  exact selector_entry_all_naturals_bound A tape s (args 0) (args 1) k M
    hsafe.2.1 hsafe.2.2 hsafe.1 hpc hs (hargs 0) (hargs 1) hbase hM hbudget

#print axioms powerTwoKernel_natCap
#print axioms ceilingSqrtKernel_natCap
#print axioms rootExponentKernel_natCap
end SchurFormal.NativeControl.Compiler
