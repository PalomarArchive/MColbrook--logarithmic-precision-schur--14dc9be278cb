module
public import Schur.TraceRankProgram
public import Schur.ScalarExecutionFrame
public section
namespace SchurFormal.TraceRankVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem rank_state_ext {s t:MachineState rankProgram}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals)
    (hm:s.memory=t.memory) (hp:s.precision=t.precision)
    (hb:s.usedBits=t.usedBits) (hs:s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

structure RankReady (s:MachineState rankProgram) (b m k:ℕ) (v:ℝ) : Prop where
  pc:s.pc=11
  status:s.status=.running
  precision:s.precision=some b
  order:s.naturals 3=m
  index:s.naturals 4=k
  zeroNat:s.naturals 5=0
  oneNat:s.naturals 6=1
  limit:s.naturals 7=m+1
  flag:s.naturals 8=0
  value:realValue (s.reals 0)=v
  half:realValue (s.reals 1)=1/2
  negHalf:realValue (s.reals 2)= -(1/2)
  one:realValue (s.reals 3)=1
  three:realValue (s.reals 4)=3
  zero:realValue (s.reals 5)=0

@[expose] noncomputable def constantsLoaded (b:ℕ) (s:MachineState rankProgram) :
    MachineState rankProgram :=
  {s with
    pc:=5
    reals:=Function.update (Function.update (Function.update (Function.update
      (Function.update s.reals 1 (roundBits b (1/2))) 2 (roundBits b (-(1/2))))
      3 (roundBits b 1)) 4 (roundBits b 3)) 5 (roundBits b 0)}

@[expose] def nativeInitialized (s:MachineState rankProgram) : MachineState rankProgram :=
  {s with
    pc:=10
    naturals:=Function.update (Function.update (Function.update
      (Function.update (Function.update s.naturals 4 0) 5 0) 6 1) 8 0) 7 (s.naturals 3+1)}

@[expose] noncomputable def initialized (b:ℕ) (s:MachineState rankProgram) :
    MachineState rankProgram := nativeInitialized (constantsLoaded b s)

theorem constants_load_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b:ℕ) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b) :
    runFrom rankProgram A tape s 5=constantsLoaded b s := by
  apply rank_state_ext
  all_goals simp [runFrom,transition,rankProgram,hpc,hs,hp,constantsLoaded]

theorem native_initialize_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (hpc:s.pc=5) (hs:s.status=.running) :
    runFrom rankProgram A tape s 5=nativeInitialized s := by
  apply rank_state_ext
  all_goals simp [runFrom,transition,rankProgram,hpc,hs,nativeInitialized,naturalOperation]

theorem initialize_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b:ℕ) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b) :
    runFrom rankProgram A tape s 10=initialized b s := by
  rw [show (10:ℕ)=5+5 by decide,runFrom_add,constants_load_steps A tape s b hpc hs hp]
  exact native_initialize_steps A tape _ rfl hs

theorem initialize_ready (s:MachineState rankProgram) (b m:ℕ) (v:ℝ)
    (hb:2 ≤ b) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hv:realValue (s.reals 0)=v) :
    RankReady ({initialized b s with pc:=11}) b m 0 v := by
  have hpow:4 ≤ (2:ℕ)^b := by
    simpa using pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hb
  have hhalf:=roundBits_exact_powerTwo b hb (-1)
  have hneg:=roundBits_exact_dyadic b hb (-1) (-1) (by norm_num;omega)
  have hone:=roundBits_exact_integer b hb 1 (by norm_num;omega)
  have hthree:=roundBits_exact_integer b hb 3 (by norm_num;omega)
  have hzero:realValue (roundBits b 0)=0 := by simp [roundBits,realValue,floatZero]
  norm_num at hhalf hneg hone hthree
  constructor <;> norm_num [initialized,nativeInitialized,constantsLoaded,hs,hp,hm,hv,
    hhalf,hneg,hone,hthree,hzero]

@[expose] noncomputable def thresholdLoaded (b k:ℕ) (s:MachineState rankProgram) :
    MachineState rankProgram :=
  {s with
    pc:=14
    reals:=Function.update (Function.update s.reals 6 (roundBits b (k:ℝ))) 7
      (roundBits b (realValue (roundBits b (k:ℝ))+realValue (s.reals 1)))}

theorem threshold_load_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b m k:ℕ) (v:ℝ) (h:RankReady s b m k v) (hk:k<m+1) :
    runFrom rankProgram A tape s 3=thresholdLoaded b k s := by
  apply rank_state_ext
  all_goals simp [runFrom,transition,rankProgram,h.pc,h.status,h.precision,h.index,h.limit,
    hk,thresholdLoaded,realOperation]

theorem threshold_loaded_value (s:MachineState rankProgram) (b m k:ℕ) (v:ℝ)
    (h:RankReady s b m k v) (hb:2 ≤ b) (hm:2*m+1<2^b) (hk:k ≤ m) :
    realValue ((thresholdLoaded b k s).reals 7)=(k:ℝ)+1/2 := by
  have hi:=rank_integer_exact b m k hb hm hk
  simpa [thresholdLoaded,hi,h.half] using rank_threshold_exact b m k hb hm hk

@[expose] noncomputable def skipped (b k:ℕ) (s:MachineState rankProgram) :
    MachineState rankProgram :=
  {thresholdLoaded b k s with pc:=11,naturals:=Function.update s.naturals 4 (k+1)}

theorem skip_two_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (k:ℕ) (hpc:s.pc=14) (hs:s.status=.running) (hk:s.naturals 4=k)
    (h1:s.naturals 6=1) (hnot:¬realValue (s.reals 0)<realValue (s.reals 7)) :
    runFrom rankProgram A tape s 2={s with pc:=11,naturals:=Function.update s.naturals 4 (k+1)} := by
  apply rank_state_ext
  all_goals simp [runFrom,transition,rankProgram,hpc,hs,hk,h1,hnot,naturalOperation]

theorem skipped_ready (s:MachineState rankProgram) (b m k:ℕ) (v:ℝ)
    (h:RankReady s b m k v) : RankReady (skipped b k s) b m (k+1) v := by
  constructor <;> simp [skipped,thresholdLoaded,h.status,h.precision,h.order,h.index,h.zeroNat,
    h.oneNat,h.limit,h.flag,h.value,h.half,h.negHalf,h.one,h.three,h.zero]

theorem skip_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b m k:ℕ) (v:ℝ) (h:RankReady s b m k v)
    (hb:2 ≤ b) (hm:2*m+1<2^b) (hk:k ≤ m) (hnot:¬v<(k:ℝ)+1/2) :
    runFrom rankProgram A tape s 5=skipped b k s := by
  have hload:=threshold_load_steps A tape s b m k v h (by omega)
  have hvalue:=threshold_loaded_value s b m k v h hb hm hk
  have hv0:realValue ((thresholdLoaded b k s).reals 0)=v := by simp [thresholdLoaded,h.value]
  rw [show (5:ℕ)=3+2 by decide,runFrom_add,hload]
  exact skip_two_steps A tape (thresholdLoaded b k s) k rfl h.status h.index h.oneNat
    (by rw [hv0,hvalue];exact hnot)

#print axioms rank_state_ext
#print axioms constants_load_steps
#print axioms native_initialize_steps
#print axioms initialize_steps
#print axioms initialize_ready
#print axioms threshold_load_steps
#print axioms threshold_loaded_value
#print axioms skip_two_steps
#print axioms skipped_ready
#print axioms skip_steps
end SchurFormal.TraceRankVM
