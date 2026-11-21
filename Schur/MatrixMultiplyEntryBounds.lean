module
public import Schur.MatrixMultiplyDotBounds
public section
namespace SchurFormal.MultiplyVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem startEntryState_sharp_naturals (s : MachineState multiplyProgram) (b n M : ℕ)
    (hNat:∀r,s.naturals r≤M) (hn:n≤M) :
    ∀r,(startEntryState s b n).naturals r≤M := by
  intro r
  simp only [startEntryState,Function.update_apply]
  split_ifs <;> first | exact hn | exact hNat r

theorem storeEntryState_sharp_naturals (s : MachineState multiplyProgram)
    (n out i j M : ℕ) (hNat:∀r,s.naturals r≤M) (hn:n≤M)
    (hi:i<n) (hj:j<n) (hend:out+2*n*n≤M) :
    ∀r,(storeEntryState s n out i j).naturals r≤M := by
  have haddr:address out n i j+1≤M:=(address_bounds (base:=out) hi hj).2.le.trans hend
  have hflat:n*i+j≤M:=by dsimp [address] at haddr;omega
  intro r
  simp only [storeEntryState,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem entryAfter_sharp_naturals (s : MachineState multiplyProgram)
    (b n a c out i j M : ℕ) (hNat:∀r,s.naturals r≤M) (hn:n≤M)
    (hi:i<n) (hj:j<n) (hc:c+2*n*n≤M) (hout:out+2*n*n≤M) :
    ∀r,(entryAfter b n a c out i j s).naturals r≤M := by
  have ht:=startEntryState_sharp_naturals s b n M hNat hn
  have hz:=dotAfter_sharp_naturals (startEntryState s b n) b n a c i j n M
    ht hn le_rfl hj hc
  exact storeEntryState_sharp_naturals
    (exitDotState (dotAfter b n a c i j (startEntryState s b n) n))
    n out i j M hz hn hi hj hout

theorem entry_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b n a c out i j M : ℕ)
    (h:EntryReady s b n a c out i j)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hi:i<n) (hj:j<n) (hc:c+2*n*n≤M) (hout:out+2*n*n≤M) :
    ∀t,t≤24*n+13 → ∀r,(runFrom multiplyProgram A tape s t).naturals r≤M^(2^24) := by
  let p:=startEntryState s b n
  let z:=dotAfter b n a c i j p n
  have hn:n≤M:=by rw [←h.order];exact hNat 0
  have hPNat:=startEntryState_sharp_naturals s b n M hNat hn
  have hZnat:=dotAfter_sharp_naturals p b n a c i j n M hPNat hn le_rfl hj hc
  have hStart:=start_entry_steps A tape s b n j h.pc h.status h.precision h.order
    h.column h.zero hj
  have hReady:=start_entry_ready s b n a c out i j h
  have hDot:=dot_steps A tape b n a c i j n p hReady
  have hToZ:runFrom multiplyProgram A tape s (4+24*n)=z:=by
    rw [runFrom_add,hStart,hDot]
  have hSmall (u:MachineState multiplyProgram) (v:ℕ) (hv:v≤24)
      (hU:∀r,u.naturals r≤M) :
      ∀t,t≤v → ∀r,(runFrom multiplyProgram A tape u t).naturals r≤M^(2^24):=by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape u M v hM
      (multiply_literal_bound M hM) hU t ht r).trans
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hv))
  have hMid:=dot_prefix_naturals A tape p b n a c i j n M hReady hM hPNat hn le_rfl hj hc
  have hFirst:=prefix_naturals_append A tape s p 4 (24*n) (M^(2^24))
    hStart (hSmall s 4 (by decide) hNat) hMid
  have hAll:=prefix_naturals_append A tape s z (4+24*n) 9 (M^(2^24))
    hToZ hFirst (hSmall z 9 (by decide) hZnat)
  intro t ht r
  exact hAll t (by omega) r

end SchurFormal.MultiplyVM

