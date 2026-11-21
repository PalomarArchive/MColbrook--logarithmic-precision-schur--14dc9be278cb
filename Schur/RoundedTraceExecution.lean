module
public import Schur.RoundedTraceProgram
public section
namespace SchurFormal.TraceSumVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem trace_loop_value {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (fuel:ℕ)
    (s:MachineState traceProgram) (b m base i:ℕ)
    (h:TraceReady s b m base i) (hfuel:i+fuel=m)
    (hacc:realValue (s.reals 0)=
      roundedPrefix b (fun j=>realValue (s.memory (address base m j j))) i) :
    (runFrom traceProgram A tape s (8*fuel+1)).pc=14 ∧
      (runFrom traceProgram A tape s (8*fuel+1)).status=.running ∧
      realValue ((runFrom traceProgram A tape s (8*fuel+1)).reals 0)=
        roundedPrefix b (fun j=>realValue (s.memory (address base m j j))) m ∧
      (runFrom traceProgram A tape s (8*fuel+1)).memory=s.memory ∧
      (runFrom traceProgram A tape s (8*fuel+1)).precision=some b ∧
      (runFrom traceProgram A tape s (8*fuel+1)).usedBits=s.usedBits := by
  induction fuel generalizing s i with
  | zero=>
    have hi:m ≤ i := by omega
    have hieq:i=m := by omega
    rw [show 8*0+1=1 by decide,return_steps A tape s b m base i h hi]
    exact ⟨rfl,h.status,by simpa [hieq] using hacc,rfl,h.precision,rfl⟩
  | succ fuel ih=>
    have hi:i<m := by omega
    rw [show 8*(fuel+1)+1=8+(8*fuel+1) by omega,
      SchurFormal.Operational.runFrom_add,entry_steps A tape s b m base i h hi]
    exact ih (entryAfter b m base i s) (i+1) (entryAfter_ready s b m base i h) (by omega)
      (by simp [entryAfter,roundedPrefix,hacc])

theorem trace_entry_return {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState traceProgram)
    (b m base:ℕ) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hbase:s.naturals 4=base) :
    (runFrom traceProgram A tape s (8*m+6)).pc=14 ∧
      (runFrom traceProgram A tape s (8*m+6)).status=.running ∧
      realValue ((runFrom traceProgram A tape s (8*m+6)).reals 0)=
        roundedPrefix b (fun j=>realValue (s.memory (address base m j j))) m ∧
      (runFrom traceProgram A tape s (8*m+6)).memory=s.memory ∧
      (runFrom traceProgram A tape s (8*m+6)).precision=some b ∧
      (runFrom traceProgram A tape s (8*m+6)).usedBits=s.usedBits := by
  rw [show 8*m+6=5+(8*m+1) by omega,SchurFormal.Operational.runFrom_add,
    initialize_steps A tape s b hpc hs hp]
  exact trace_loop_value A tape m (initialized b s) b m base 0
    (initialize_ready s b m base hs hp hm hbase) (by omega)
    (by simp [initialized,roundedPrefix,roundBits,realValue,floatZero])

theorem trace_matrix_return {n cap m:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState traceProgram)
    (b base:ℕ) (C:Matrix (Fin m) (Fin m) ℂ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hbase:s.naturals 4=base)
    (hmem:∀i j,memoryComplex s.memory base m i.val j.val=C i j) :
    (runFrom traceProgram A tape s (8*m+6)).pc=14 ∧
      (runFrom traceProgram A tape s (8*m+6)).status=.running ∧
      realValue ((runFrom traceProgram A tape s (8*m+6)).reals 0)=RoundedSum.roundedTrace b C ∧
      (runFrom traceProgram A tape s (8*m+6)).memory=s.memory ∧
      (runFrom traceProgram A tape s (8*m+6)).precision=some b ∧
      (runFrom traceProgram A tape s (8*m+6)).usedBits=s.usedBits ∧
      (∀j,j<8*m+6 → (runFrom traceProgram A tape s j).pc≠14) := by
  obtain ⟨hret,hstatus,hvalue,hmemory,hprec,hbits⟩:=trace_entry_return A tape s b m base hpc hs hp hm hbase
  rw [roundedPrefix_matrix b m base s.memory C hmem] at hvalue
  exact ⟨hret,hstatus,hvalue,hmemory,hprec,hbits,
    runFrom_prefix_avoids_halt A tape s (8*m+6) hstatus 14 0 rfl⟩

#print axioms trace_loop_value
#print axioms trace_entry_return
#print axioms trace_matrix_return
end SchurFormal.TraceSumVM
