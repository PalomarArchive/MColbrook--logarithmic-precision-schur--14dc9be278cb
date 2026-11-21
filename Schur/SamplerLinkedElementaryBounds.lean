module
public import Schur.SamplerLogBounds
public import Schur.SamplerAtanBounds
public import Schur.SamplerTrigReset
public import Schur.SubroutineReturnBounds
public import Schur.NativePowerTwoBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler PowerTwoVM SamplerLogVM SamplerAtanVM SamplerTrigVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem linked_power_natural_bounds {Q : Program}
    (e : SubroutineEmbedding powerProgram Q) (hactive:∀pc,pc≠7 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (width M : ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running)
    (hw:s.naturals (e.naturals 3)=width)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^width≤M) :
    ∀t,t≤3*width+5 → ∀r,(runFrom Q A tape s t).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hret:=power_evaluate_entry A tape src width rfl hs hw
  apply subroutine_prefix_naturals_bound e 7 5 rfl hactive A tape s (3*width+5)
    M hpc hret.2.1 hNat
  intro t ht r
  exact power_entry_prefix_nat_bound A tape src width M t rfl hs hw
    (fun r=>hNat (e.naturals r)) hM (by simpa only [hw] using hNat (e.naturals 3))
    hpow ht r

theorem linked_log_natural_bounds {Q : Program}
    (e : SubroutineEmbedding logProgram Q) (hactive:∀pc,pc≠26 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (b J M : ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hb:2≤b) (hJ:s.naturals (e.naturals 4)=J)
    (hv:-1<realValue (s.reals (e.reals 5)))
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hbudget:2*J+2≤M)
    (hLiteral:NativeLiteralBound logProgram M) :
    (∀t,t≤11*J+15 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^11)) ∧
    ∀r,(runFrom Q A tape s (11*J+15)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have h:=log_entry_natural_bounds A tape src b J M rfl hs hp hb hJ hv
    hM (fun r=>hNat (e.naturals r)) hbudget hLiteral
  constructor
  · apply subroutine_prefix_naturals_bound e 26 0
      (log_code_outside 26 (Or.inr (by decide))) hactive A tape s (11*J+15)
      (M^(2^11)) hpc h.1.2
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact h.2.2
  · exact subroutine_return_naturals_bound e 26 0
      (log_code_outside 26 (Or.inr (by decide))) hactive A tape s (11*J+15)
      M hpc h.1.2 hNat h.2.1

theorem linked_atan_natural_bounds {Q : Program}
    (e : SubroutineEmbedding atanProgram Q) (hactive:∀pc,pc≠26 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (b J M : ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hb:2≤b) (hJ:s.naturals (e.naturals 4)=J)
    (hd:0<s.naturals (e.naturals 7))
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hbudget:2*J+2≤M)
    (hLiteral:NativeLiteralBound atanProgram M) :
    (∀t,t≤11*J+14 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^11)) ∧
    ∀r,(runFrom Q A tape s (11*J+14)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have h:=atan_entry_natural_bounds A tape src b J M rfl hs hp hb hJ hd
    hM (fun r=>hNat (e.naturals r)) hbudget hLiteral
  constructor
  · apply subroutine_prefix_naturals_bound e 26 0
      (atan_code_outside 26 (Or.inr (by decide))) hactive A tape s (11*J+14)
      (M^(2^11)) hpc h.1.2
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact h.2.2
  · exact subroutine_return_naturals_bound e 26 0
      (atan_code_outside 26 (Or.inr (by decide))) hactive A tape s (11*J+14)
      M hpc h.1.2 hNat h.2.1

theorem trigBudget_power_bound (M : ℕ) (hM:2≤M)
    (hLiteral:nativeLiteralBudget trigProgram+2≤M) :
    (trigBudget M)^4≤M^(2^16) := by
  have hBase:trigBudgetBase M≤M^2:=by
    dsimp [trigBudgetBase]
    nlinarith
  calc
    (trigBudget M)^4≤(((M^2)^2)^(2^12))^4:=
      Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hBase 2) (2^12)) 4
    _=M^(2^16):=by simp only [←pow_mul];norm_num

theorem linked_trig_natural_bounds {Q : Program}
    (e : SubroutineEmbedding trigProgram Q) (hactive:∀pc,pc≠28 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (b J offset M : ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hb:2≤b) (hJ:s.naturals (e.naturals 4)=J)
    (ho:s.naturals (e.naturals 7)=offset) (hoffset:offset≤1)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hbudget:(2*J+4)^2≤M)
    (hLiteral:nativeLiteralBudget trigProgram+2≤M) :
    (∀t,t≤12*(J-1)+15 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^16)) ∧
    ∀r,(runFrom Q A tape s (12*(J-1)+15)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hsrcNat:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hlinear:2*J+4≤M:=
    (Nat.le_self_pow (by decide) (2*J+4)).trans hbudget
  have h:=trig_entry_prefix_bounded A tape src b J offset M rfl hs hp hb hJ ho hoffset
    (fun r=>(hsrcNat r).trans (Nat.le_self_pow (by decide) M)) hlinear
  constructor
  · apply subroutine_prefix_naturals_bound e 28 0
      (trig_code_outside 28 (Or.inr (by decide))) hactive A tape s (12*(J-1)+15)
      (M^(2^16)) hpc h.1.2
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · intro t ht r
      exact (h.2 t ht r).trans (trigBudget_power_bound M hM hLiteral)
  · exact subroutine_return_naturals_bound e 28 0
      (trig_code_outside 28 (Or.inr (by decide))) hactive A tape s (12*(J-1)+15)
      M hpc h.1.2 hNat
      (trig_entry_return_naturals A tape src b J offset M rfl hs hp hb hJ ho hoffset
        hM hsrcNat hbudget)

end SchurFormal.Operational
