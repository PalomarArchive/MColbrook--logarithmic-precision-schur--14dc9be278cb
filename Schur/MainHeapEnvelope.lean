module
public import Schur.MainNativeEnvelope
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

theorem main_envelope_order_succ (n kd kp:ℕ) (hv:Valid n kd kp):
    n+1≤mainEnvelopeBase n kd kp^2:=by
  have hh:=main_envelope_basic n kd kp hv
  let B:=mainEnvelopeBase n kd kp
  have hn:n≤B:=hh.2.2.2.2.1
  have hB:2≤B:=by have:=(main_envelope_base_bounds n kd kp).1;omega
  have hp:B*2≤B*B:=Nat.mul_le_mul_left B hB
  rw [pow_two]
  nlinarith

theorem main_envelope_heap_capacity (n kd kp:ℕ) (hv:Valid n kd kp):
    BFSHeap.capacity n+1≤mainNativeEnvelope n kd kp:=by
  let B:=mainEnvelopeBase n kd kp
  have hn:n+1≤B^2:=main_envelope_order_succ n kd kp hv
  have hB:2^30≤B:=(main_envelope_base_bounds n kd kp).1
  have hC:2^25*(n+1)^2≤B^5:=by
    calc
      2^25*(n+1)^2≤B*(B^2)^2:=Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hn 2)
      _=B^5:=by ring
  have hp:B^5+1≤B^6:=by
    have hpos:0<B^5:=Nat.pow_pos (by omega)
    have hm:B^5*2≤B^5*B:=Nat.mul_le_mul_left _ (by omega)
    rw [show B^6=B^5*B by rw [pow_succ]]
    omega
  have hc:BFSHeap.capacity n+1≤B^6:=by have:=BFSHeap.capacity_polynomial n;omega
  exact hc.trans (main_envelope_power_bound n kd kp 6 (by decide))

theorem main_envelope_entry_cap (n kd kp:ℕ) (hv:Valid n kd kp):
    n^3+1≤mainNativeEnvelope n kd kp:=by
  let B:=mainEnvelopeBase n kd kp
  have hn:n≤B:=(main_envelope_basic n kd kp hv).2.2.2.2.1
  have hB:2≤B:=by have:=(main_envelope_base_bounds n kd kp).1;omega
  have hp:B^3+1≤B^4:=by
    have hpos:0<B^3:=Nat.pow_pos (by omega)
    have hm:B^3*2≤B^3*B:=Nat.mul_le_mul_left _ hB
    rw [show B^4=B^3*B by rw [pow_succ]]
    omega
  exact ((Nat.add_le_add_right (Nat.pow_le_pow_left hn 3) 1).trans hp).trans
    (main_envelope_power_bound n kd kp 4 (by decide))

theorem main_envelope_series_budget (n kd kp:ℕ) (hv:Valid n kd kp):
    (2*(requestParameters n kd kp).J+4)^2≤mainNativeEnvelope n kd kp:=by
  let B:=mainEnvelopeBase n kd kp
  have hB:2^30≤B:=(main_envelope_base_bounds n kd kp).1
  have hJ:(requestParameters n kd kp).J≤B:=by
    have h:=(main_envelope_basic n kd kp hv).2.2.2.2.2 190
    simpa only [scheduleValue_series n kd kp hv] using h
  have hh:2*(requestParameters n kd kp).J+4≤B^2:=by
    have hm:B*4≤B*B:=Nat.mul_le_mul_left _ (by omega)
    rw [pow_two]
    nlinarith
  exact (Nat.pow_le_pow_left hh 2).trans (by
    rw [←pow_mul]
    exact main_envelope_power_bound n kd kp 4 (by decide))

theorem main_envelope_tape_capacity (n kd kp:ℕ) (hv:Valid n kd kp):
    2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG+1≤
      mainNativeEnvelope n kd kp:=by
  let B:=mainEnvelopeBase n kd kp
  have hB:2^30≤B:=(main_envelope_base_bounds n kd kp).1
  have hn:n≤B:=(main_envelope_basic n kd kp hv).2.2.2.2.1
  have val:∀i:Fin 441,scheduleValue n kd kp i≤B:=(main_envelope_basic n kd kp hv).2.2.2.2.2
  have hw:(requestParameters n kd kp).mU≤B:=by simpa only [scheduleValue_word n kd kp hv] using val 180
  have hg:(requestParameters n kd kp).mG≤B:=by simpa only [scheduleValue_gridWord n kd kp hv] using val 94
  have hh:2*(requestParameters n kd kp).mU*n^3≤2*B^4:=by
    calc
      2*(requestParameters n kd kp).mU*n^3≤2*B*B^3:=Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) (Nat.pow_le_pow_left hn 3)
      _=2*B^4:=by ring
  have hp:2*B^4+2*B+1≤B^6:=by
    have hb0:0<B:=by omega
    have hb1:1≤B^4:=Nat.one_le_pow _ _ (by omega)
    have hb2:B≤B^4:=by exact Nat.le_self_pow (by decide) B
    have hm:B^4*5≤B^4*B:=Nat.mul_le_mul_left _ (by omega)
    have hs:B^5≤B^6:=Nat.pow_le_pow_right (by omega) (by decide)
    have hsum:2*B^4+2*B+1≤B^5:=by
      rw [show B^5=B^4*B by rw [pow_succ]]
      omega
    exact hsum.trans hs
  have ht:2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG+1≤B^6:=by omega
  exact ht.trans (main_envelope_power_bound n kd kp 6 (by decide))

end SchurFormal.MainVM
