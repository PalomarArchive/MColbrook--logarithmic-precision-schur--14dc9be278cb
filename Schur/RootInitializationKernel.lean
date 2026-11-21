module
public import Schur.RootInitializationTail
public import Schur.QRFactorIdentityCall
public section
namespace SchurFormal.RootInitializationVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

@[expose] noncomputable def rootInitializedMemory (memory:ℕ→BinaryFloat)
    (b n basis markers cells:ℕ) (ax ay:BinaryFloat):ℕ→BinaryFloat:=by
  classical
  let a:=fun address=>if ∃i,i<n ∧ address=basis+2*(n+1)*i then roundBits b 1 else memory address
  let c:=Function.update a markers (roundBits b 1)
  let d:=Function.update c cells (roundBits b (realValue ax-4))
  let e:=Function.update d (cells+1) (roundBits b (realValue ax+4))
  let f:=Function.update e (cells+2) (roundBits b (realValue ay-4))
  exact Function.update f (cells+3) (roundBits b (realValue ay+4))

theorem root_initial_entry_return {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rootProgram) (b n basis markers cells:ℕ) (ax ay:BinaryFloat)
    (hb:2≤b) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hbase:s.naturals 33=basis) (hm:s.naturals 34=markers)
    (hc:s.naturals 35=cells) (hx:s.reals 4=ax) (hy:s.reals 5=ay):
    let out:=runFrom rootProgram A tape s (5*n+28)
    RootContext out b n basis markers cells ax ay ∧ out.pc=99 ∧ out.usedBits=s.usedBits ∧
      out.memory=rootInitializedMemory s.memory b n basis markers cells ax ay:=by
  let p:=rootPrepare s b
  have cp:RootContext p b n basis markers cells ax ay:=
    root_prepare_context s b n basis markers cells ax ay hs hp hn hbase hm hc hx hy
  have ep:=root_prepare_steps A tape s b hpc hs hp
  have p3:p.naturals 3=n:=by simp [p,rootPrepare,hn]
  have p4:p.naturals 4=basis:=by simp [p,rootPrepare,hbase]
  have p5:p.naturals 5=2*(n+1):=by simp [p,rootPrepare,hn]
  let q:=runFrom rootProgram A tape p (5*n+3)
  have hq:=root_diagonal_call A tape p b n basis markers cells ax ay rfl cp p3 p4 p5
  have cq:RootContext q b n basis markers cells ax ay:=hq.1
  have qpc:q.pc=50:=hq.2.1
  have qOne:q.reals 0=roundBits b 1:=by
    rw [hq.2.2.2.1]
    simp [p,rootPrepare]
  have he:runFrom rootProgram A tape s (5*n+28)=rootTail q b:=by
    rw [show 5*n+28=8+((5*n+3)+17) by omega,runFrom_add,ep,runFrom_add]
    exact root_tail_steps A tape q b hb qpc cq.status cq.precision cq.zero cq.one
  have hmem:q.memory=(fun a=>if ∃i,i<n ∧ a=basis+2*(n+1)*i then roundBits b 1 else s.memory a):=by
    funext a
    have hh:=hq.2.2.2.2 a
    change q.memory a=(if ∃i,i<n ∧ a=basis+2*(n+1)*i then p.reals 0 else p.memory a) at hh
    simpa [p,rootPrepare] using hh
  rw [he]
  refine ⟨root_tail_context q b n basis markers cells ax ay cq,rfl,hq.2.2.1,?_⟩
  simp only [rootTail,rootInitializedMemory,cq.markers,cq.cells,cq.alphaX,cq.alphaY,qOne,hmem]

theorem rootInitializedMemory_outside (memory:ℕ→BinaryFloat)
    (b n basis markers cells a:ℕ) (ax ay:BinaryFloat)
    (hb:a<basis ∨ basis+2*n*n≤a) (hm:a≠markers) (hc:a<cells ∨ cells+4≤a):
    rootInitializedMemory memory b n basis markers cells ax ay a=memory a:=by
  have hdiag:¬∃i,i<n ∧ a=basis+2*(n+1)*i:=by
    rintro ⟨i,hi,he⟩
    have hidx:i+1≤n:=by omega
    rcases hb with hb|hb
    · nlinarith
    · have hprod:=Nat.mul_le_mul_left (n+1) hidx
      nlinarith
  have h0:a≠cells:=by omega
  have h1:a≠cells+1:=by omega
  have h2:a≠cells+2:=by omega
  have h3:a≠cells+3:=by omega
  simp [rootInitializedMemory,Function.update_apply,h0,h1,h2,h3,hm,hdiag]

end SchurFormal.RootInitializationVM
