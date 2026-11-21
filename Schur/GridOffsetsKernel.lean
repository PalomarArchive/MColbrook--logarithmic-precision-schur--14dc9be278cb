module
public import Schur.GridOffsetsCalls
public import Schur.QRStorageFrame
public section
namespace SchurFormal.GridOffsetsVM
open Operational RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

structure GridOffsetsReturn {cap:ℕ} (tape:FairBitTape cap)
    (s t:MachineState gridProgram) (start m b H:ℕ) : Prop where
  pc:t.pc=60
  status:t.status=.running
  precision:t.precision=some b
  bits:t.usedBits=start+2*m
  memory:t.memory=s.memory
  first:t.naturals 11=readWord tape start m
  second:t.naturals 12=readWord tape (start+m) m
  alpha:realValue (t.reals 9)=(2:ℝ)^(3-(H:ℤ))*((readWord tape start m:ℝ)/(2:ℝ)^m)
  beta:realValue (t.reals 10)=(2:ℝ)^(3-(H:ℤ))*((readWord tape (start+m) m:ℝ)/(2:ℝ)^m)
  spacing:t.reals 8=s.reals 8
  width:t.naturals 16=m

theorem grid_entry_return {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState gridProgram) (start m b H:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 16=m) (hused:s.usedBits=start) (hcap:start+2*m≤cap)
    (hb:2≤b) (hmb:m≤b) (storage:StorageInvariant s)
    (hstep:realValue (s.reals 8)=(2:ℝ)^(3-(H:ℤ))) :
    GridOffsetsReturn tape s (runFrom gridProgram A tape s (10*m+34)) start m b H:=by
  let p:=gridInitialize s
  have p3:p.naturals 3=m:=by simp [p,gridInitialize,hm]
  have hInit:=grid_initialize_steps A tape s hpc hs
  let q:=runFrom gridProgram A tape p (10*m+29)
  have hq:GridPairReturn tape p q start m b:=grid_pair_call A tape p start m b rfl hs hp p3 hused hcap hb hmb
  have pStorage:StorageInvariant p:=by change StorageInvariant s;exact storage
  have fits:=runFrom_storageFits gridProgram A tape p pStorage (10*m+29) b hq.precision
  have qstep:realValue (q.reals 8)=(2:ℝ)^(3-(H:ℤ)):=by
    rw [hq.realFrame 8 (by decide)]
    exact hstep
  have alpha:realValue ((gridFinish q b).reals 9)=
      (2:ℝ)^(3-(H:ℤ))*((readWord tape start m:ℝ)/(2:ℝ)^m):=by
    change realValue (roundBits b (realValue (q.reals 2)*realValue (q.reals 8)))=_
    rw [qstep,roundBits_exact_scaled b hb (q.reals 2) (fits.2.1 2) (3-(H:ℤ)),hq.firstValue]
    ring
  have beta:realValue ((gridFinish q b).reals 10)=
      (2:ℝ)^(3-(H:ℤ))*((readWord tape (start+m) m:ℝ)/(2:ℝ)^m):=by
    change realValue (roundBits b (realValue (q.reals 3)*realValue (q.reals 8)))=_
    rw [qstep,roundBits_exact_scaled b hb (q.reals 3) (fits.2.1 3) (3-(H:ℤ)),hq.secondValue]
    ring
  have hFinish:=grid_finish_steps A tape q b hq.pc hq.status hq.precision
  have he:runFrom gridProgram A tape s (10*m+34)=gridFinish q b:=by
    rw [show 10*m+34=2+((10*m+29)+3) by omega,runFrom_add,hInit,runFrom_add,hFinish]
  rw [he]
  refine ⟨rfl,hq.status,hq.precision,hq.bits,hq.memory,hq.first,hq.second,alpha,beta,?_,?_⟩
  · change q.reals 8=s.reals 8
    exact hq.realFrame 8 (by decide)
  · change q.naturals 16=m
    rw [hq.naturalFrame 16 (by decide)]
    exact hm

theorem grid_entry_active {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState gridProgram) (start m b H:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 16=m) (hused:s.usedBits=start) (hcap:start+2*m≤cap)
    (hb:2≤b) (hmb:m≤b) (storage:StorageInvariant s)
    (hstep:realValue (s.reals 8)=(2:ℝ)^(3-(H:ℤ))) :
    ∀u,u<10*m+34 → (runFrom gridProgram A tape s u).pc≠60:=by
  have h:=grid_entry_return A tape s start m b H hpc hs hp hm hused hcap hb hmb storage hstep
  exact runFrom_prefix_avoids_halt A tape s (10*m+34) h.status 60 24 grid_code_60

end SchurFormal.GridOffsetsVM
