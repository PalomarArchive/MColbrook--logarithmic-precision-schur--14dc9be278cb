module
public import Schur.MatrixMultiplyStorage
public import Schur.ExecutionComposition
public import Mathlib.Tactic
public section
namespace SchurFormal.AdjointVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

@[expose] def adjointProgram : Program where
  realRegisters:=3
  extraNaturals:=11
  extraLabels:=40
  literals:=1
  constants:=fun _=>0
  code pc:=match pc.val with
    | 0=>.literal 2 0 1
    | 1=>.naturalArithmetic .mul 6 3 3 2
    | 2=>.natural 7 0 3
    | 3=>.natural 12 1 4
    | 4=>.natural 13 2 5
    | 5=>.naturalLess 7 6 6 40
    | 6=>.naturalArithmetic .mul 8 7 13 7
    | 7=>.naturalArithmetic .add 8 8 4 8
    | 8=>.load 0 8 9
    | 9=>.naturalArithmetic .add 8 8 12 10
    | 10=>.load 1 8 11
    | 11=>.arithmetic .sub 1 2 1 12
    | 12=>.naturalArithmetic .div 9 7 3 13
    | 13=>.naturalArithmetic .mod 10 7 3 14
    | 14=>.naturalArithmetic .mul 11 10 3 15
    | 15=>.naturalArithmetic .add 11 11 9 16
    | 16=>.naturalArithmetic .mul 11 11 13 17
    | 17=>.naturalArithmetic .add 11 11 5 18
    | 18=>.store 11 0 19
    | 19=>.naturalArithmetic .add 11 11 12 20
    | 20=>.store 11 1 21
    | 21=>.naturalArithmetic .add 7 7 12 5
    | _=>.halt 5

instance : NeZero adjointProgram.realRegisters := ⟨by decide⟩

theorem state_ext {s t : MachineState adjointProgram}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals)
    (hm:s.memory=t.memory) (hp:s.precision=t.precision)
    (hb:s.usedBits=t.usedBits) (hs:s.status=t.status) : s=t := by
  cases s;cases t;simp_all

@[expose] def sourceAddress (source k : ℕ) : ℕ:=source+2*k
@[expose] def targetAddress (m target k : ℕ) : ℕ:=target+2*(m*(k%m)+k/m)

structure Ready (s : MachineState adjointProgram) (b m source target k : ℕ) : Prop where
  pc:s.pc=5
  status:s.status=.running
  precision:s.precision=some b
  order:s.naturals 3=m
  source:s.naturals 4=source
  target:s.naturals 5=target
  count:s.naturals 6=m*m
  index:s.naturals 7=k
  one:s.naturals 12=1
  two:s.naturals 13=2
  zero:realValue (s.reals 2)=0

@[expose] noncomputable def initialized (s : MachineState adjointProgram) (b m : ℕ) :
    MachineState adjointProgram :=
  {s with
    pc:=5
    reals:=Function.update s.reals 2 (roundBits b 0)
    naturals:=Function.update (Function.update (Function.update
      (Function.update s.naturals 6 (m*m)) 7 0) 12 1) 13 2}

@[expose] noncomputable def entryAfter (s : MachineState adjointProgram)
    (b m source target k : ℕ) : MachineState adjointProgram :=
  let src:=sourceAddress source k
  let dst:=targetAddress m target k
  let im:=roundBits b (-realValue (s.memory (src+1)))
  {s with
    pc:=5
    reals:=Function.update (Function.update s.reals 0 (s.memory src)) 1 im
    naturals:=Function.update (Function.update (Function.update
      (Function.update (Function.update s.naturals 8 (src+1)) 9 (k/m)) 10 (k%m))
      11 (dst+1)) 7 (k+1)
    memory:=Function.update (Function.update s.memory dst (s.memory src)) (dst+1) im}

theorem initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) :
    runFrom adjointProgram A tape s 5=initialized s b m := by
  apply state_ext
  all_goals simp [runFrom,transition,adjointProgram,hpc,hs,hp,hm,
    initialized,naturalOperation]

theorem initialized_ready (s : MachineState adjointProgram) (b m source target : ℕ)
    (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hsrc:s.naturals 4=source) (hout:s.naturals 5=target) :
    Ready (initialized s b m) b m source target 0 := by
  constructor <;> simp [initialized,Function.update_apply,Fin.ext_iff,
    adjointProgram,hs,hp,hm,hsrc,hout,roundBits,realValue,floatZero]

@[expose] noncomputable def conjugateLoaded (s : MachineState adjointProgram)
    (b source k : ℕ) : MachineState adjointProgram :=
  let src:=sourceAddress source k
  {s with
    pc:=12
    reals:=Function.update (Function.update s.reals 0 (s.memory src)) 1
      (roundBits b (-realValue (s.memory (src+1))))
    naturals:=Function.update s.naturals 8 (src+1)}

set_option maxRecDepth 65536 in
theorem load_conjugate_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m source target k : ℕ)
    (h:Ready s b m source target k) (hk:k<m*m) :
    runFrom adjointProgram A tape s 7=conjugateLoaded s b source k := by
  apply state_ext
  all_goals simp [runFrom,transition,adjointProgram,naturalOperation,realOperation,
    h.pc,h.status,h.precision,h.order,h.source,h.target,h.count,h.index,h.one,h.two,
    h.zero,hk,conjugateLoaded,sourceAddress,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm]

set_option maxRecDepth 65536 in
theorem store_conjugate_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m source target k : ℕ)
    (h:Ready s b m source target k) (hm0:m≠0) :
    runFrom adjointProgram A tape (conjugateLoaded s b source k) 10=
      entryAfter s b m source target k := by
  apply state_ext
  all_goals simp [runFrom,transition,adjointProgram,naturalOperation,realOperation,
    h.pc,h.status,h.precision,h.order,h.source,h.target,h.count,h.index,h.one,h.two,
    h.zero,hm0,conjugateLoaded,entryAfter,sourceAddress,targetAddress,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm]

theorem entry_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m source target k : ℕ)
    (h:Ready s b m source target k) (hk:k<m*m) :
    runFrom adjointProgram A tape s 17=entryAfter s b m source target k := by
  have hm0:m≠0:=by
    rintro rfl
    simp at hk
  rw [show (17:ℕ)=7+10 by decide,runFrom_add,
    load_conjugate_steps A tape s b m source target k h hk,
    store_conjugate_steps A tape s b m source target k h hm0]

theorem entry_ready (s : MachineState adjointProgram) (b m source target k : ℕ)
    (h:Ready s b m source target k) :
    Ready (entryAfter s b m source target k) b m source target (k+1) := by
  constructor <;> simp [entryAfter,Function.update_apply,Fin.ext_iff,adjointProgram,
    h.status,h.precision,h.order,h.source,h.target,h.count,h.one,h.two,h.zero]

@[expose] noncomputable def loopAfter (b m source target : ℕ)
    (s : MachineState adjointProgram) (k : ℕ) : ℕ → MachineState adjointProgram
  | 0=>s
  | l+1=>loopAfter b m source target (entryAfter s b m source target k) (k+1) l

theorem loop_ready (s : MachineState adjointProgram) (b m source target k l : ℕ)
    (h:Ready s b m source target k) :
    Ready (loopAfter b m source target s k l) b m source target (k+l) := by
  induction l generalizing s k with
  | zero=>simpa only [loopAfter,Nat.add_zero] using h
  | succ l ih=>
    have hr:=ih (entryAfter s b m source target k) (k+1) (entry_ready _ _ _ _ _ _ h)
    simpa only [loopAfter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr

theorem loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m source target k l : ℕ)
    (h:Ready s b m source target k) (hk:k+l≤m*m) :
    runFrom adjointProgram A tape s (17*l)=loopAfter b m source target s k l := by
  induction l generalizing s k with
  | zero=>rfl
  | succ l ih=>
    rw [show 17*(l+1)=17+17*l by omega,runFrom_add,entry_steps A tape s b m source target k h (by omega)]
    exact ih _ (k+1) (entry_ready _ _ _ _ _ _ h) (by omega)

@[expose] noncomputable def adjointAfter (s : MachineState adjointProgram)
    (b m source target : ℕ) : MachineState adjointProgram :=
  {loopAfter b m source target (initialized s b m) 0 (m*m) with pc:=40}

theorem adjoint_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m source target : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hsrc:s.naturals 4=source) (hout:s.naturals 5=target) :
    runFrom adjointProgram A tape s (17*(m*m)+6)=adjointAfter s b m source target := by
  have hr:=initialized_ready s b m source target hs hp hm hsrc hout
  have hLoop:=loop_steps A tape (initialized s b m) b m source target 0 (m*m) hr (by omega)
  have hend:=loop_ready (initialized s b m) b m source target 0 (m*m) hr
  have he:0+m*m=m*m:=by omega
  rw [he] at hend
  have hFinish:runFrom adjointProgram A tape
      (loopAfter b m source target (initialized s b m) 0 (m*m)) 1=
      adjointAfter s b m source target := by
    simp [runFrom,transition,adjointProgram,hend.pc,hend.status,hend.count,hend.index,adjointAfter]
  rw [show 17*(m*m)+6=5+(17*(m*m)+1) by omega,runFrom_add,
    initialize_steps A tape s b m hpc hs hp hm,runFrom_add,hLoop,hFinish]

theorem loop_frame (s : MachineState adjointProgram) (b m source target k l : ℕ) :
    (loopAfter b m source target s k l).precision=s.precision ∧
    (loopAfter b m source target s k l).usedBits=s.usedBits ∧
    (loopAfter b m source target s k l).status=s.status := by
  induction l generalizing s k with
  | zero=>exact ⟨rfl,rfl,rfl⟩
  | succ l ih=>exact ih _ (k+1)

theorem adjoint_frame (s : MachineState adjointProgram) (b m source target : ℕ) :
    (adjointAfter s b m source target).pc=40 ∧
    (adjointAfter s b m source target).precision=s.precision ∧
    (adjointAfter s b m source target).usedBits=s.usedBits ∧
    (adjointAfter s b m source target).status=s.status := by
  have h:=loop_frame (initialized s b m) b m source target 0 (m*m)
  exact ⟨rfl,h.1,h.2.1,h.2.2⟩

theorem adjoint_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m source target : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hsrc:s.naturals 4=source) (hout:s.naturals 5=target) :
    (runFrom adjointProgram A tape s (17*(m*m)+6)).pc=40 ∧
    (runFrom adjointProgram A tape s (17*(m*m)+6)).status=.running ∧
    ∀t,t<17*(m*m)+6 → (runFrom adjointProgram A tape s t).pc≠40 := by
  have h:=adjoint_entry_return A tape s b m source target hpc hs hp hm hsrc hout
  have hF:=adjoint_frame s b m source target
  have hS:(runFrom adjointProgram A tape s (17*(m*m)+6)).status=.running:=by
    rw [h,hF.2.2.2];exact hs
  refine ⟨by rw [h];exact hF.1,hS,?_⟩
  exact runFrom_prefix_avoids_halt A tape s _ hS 40 5 rfl

end SchurFormal.AdjointVM
