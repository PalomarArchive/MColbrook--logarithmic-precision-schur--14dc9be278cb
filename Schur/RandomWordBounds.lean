module
public import Schur.RandomWordFinish
public import Schur.MachineNaturalBounds
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.RandomWordVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem word_literal_bound (M : ℕ) (hM : 2≤M) : NativeLiteralBound wordProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [wordProgram] at hc <;> cases hc <;> omega

theorem word_initialize_naturals (s : MachineState wordProgram) (M : ℕ) (hM : 2≤M)
    (h : ∀r,s.naturals r≤M) : ∀r,(wordInitialize s).naturals r≤M := by
  intro r
  simp only [wordInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem word_after_naturals {cap : ℕ} (tape : FairBitTape cap) (start m k M : ℕ)
    (s : MachineState wordProgram) (hReady : WordReady s m 0 0 1)
    (hNat : ∀r,s.naturals r≤M) (hk : k≤m) (hm : m≤M) (hpow : 2^m≤M) :
    ∀r,(wordAfter tape start s k).naturals r≤M := by
  have hr:=wordAfter_ready tape start m s hReady k
  have hp : 2^k≤M:=(Nat.pow_le_pow_right (by decide : 0<2) hk).trans hpow
  have hw : readWord tape start k≤M:=(readWord_lt tape start k).le.trans hp
  intro r
  by_cases h4:r=4
  · subst r
    rw [hr.index]
    omega
  by_cases h5:r=5
  · subst r
    rw [hr.word]
    exact hw
  by_cases h6:r=6
  · subst r
    rw [hr.power]
    exact hp
  rw [(wordAfter_frame tape start s k).2.2.2 r h4 h5 h6]
  exact hNat r

theorem word_loop_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (start m k M : ℕ)
    (hReady : WordReady s m 0 0 1) (hused : s.usedBits=start)
    (hcap : start+m≤cap) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hk : k≤m) (hm : m≤M) (hpow : 2^m≤M) :
    ∀t,t≤5*k → ∀r,(runFrom wordProgram A tape s t).naturals r≤M^(2^5) := by
  intro t ht r
  let q:=t/5
  let rem:=t%5
  have hq:q≤k:=by dsimp [q];omega
  have hqm:q≤m:=hq.trans hk
  have hrem:rem≤5:=by dsimp [rem];omega
  have hEq:t=5*q+rem:=by dsimp [q,rem];omega
  have hBoundary:=word_after_naturals tape start m q M s hReady hNat hqm hm hpow
  have hRun:=wordAfter_steps A tape start m s hReady hused hcap q hqm
  rw [hEq,runFrom_add,hRun]
  exact runFrom_prefix_naturals_bound A tape (wordAfter tape start s q) M 5 hM
    (word_literal_bound M hM) hBoundary rem hrem r

theorem word_entry_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (start m b M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hm : s.naturals 3=m)
    (hused : s.usedBits=start) (hcap : start+m≤cap)
    (hb : 2≤b) (hp : s.precision=some b)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hpow : 2^m≤M) :
    ∀t,t≤5*m+10 → ∀r,(runFrom wordProgram A tape s t).naturals r≤M^(2^6) := by
  intro t ht r
  have hmM:m≤M:=by simpa only [hm] using hNat 3
  have hInitNat:=word_initialize_naturals s M hM hNat
  have hReady:=word_initialize_ready s m hs hm
  by_cases hshort:t≤6
  · exact runFrom_prefix_naturals_bound A tape s M 6 hM
      (word_literal_bound M hM) hNat t hshort r
  have hInit:=word_initialize_steps A tape s hpc hs
  by_cases hloop:t≤6+5*m
  · have hRec:=word_loop_prefix_naturals A tape (wordInitialize s) start m m M
      hReady hused hcap hM hInitNat le_rfl hmM hpow (t-6) (by omega) r
    have hEq:t=6+(t-6):=by omega
    rw [hEq,runFrom_add,hInit]
    exact hRec.trans (Nat.pow_le_pow_right (by omega) (by decide))
  · have hBoundary:=word_after_naturals tape start m m M (wordInitialize s)
      hReady hInitNat le_rfl hmM hpow
    have hRun:=wordAfter_steps A tape start m (wordInitialize s) hReady hused hcap m le_rfl
    have hEq:t=6+5*m+(t-(6+5*m)):=by omega
    rw [hEq,runFrom_add,runFrom_add,hInit,hRun]
    exact (runFrom_prefix_naturals_bound A tape (wordAfter tape start (wordInitialize s) m)
      M 4 hM (word_literal_bound M hM) hBoundary (t-(6+5*m)) (by omega) r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))

theorem word_entry_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (start m b M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hm : s.naturals 3=m)
    (hused : s.usedBits=start) (hcap : start+m≤cap)
    (hb : 2≤b) (hp : s.precision=some b)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hpow : 2^m≤M) :
    ∀t,∀r,(runFrom wordProgram A tape s t).naturals r≤M^(2^6) := by
  apply runFrom_bound_of_active_return A tape s (5*m+10) _ 15 5 rfl
  · rw [word_sample_return_steps A tape s start m b hpc hs hm hused hcap hb hp]
    rfl
  · exact word_entry_prefix_naturals A tape s start m b M hpc hs hm hused hcap hb hp
      hM hNat hpow

end SchurFormal.RandomWordVM
