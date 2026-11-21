module
public import Schur.RootInitializationCodes
public import Schur.RootInitializationSetup
public section
namespace SchurFormal.RootInitializationVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

@[expose] noncomputable def rootTail (s:MachineState rootProgram) (b:ℕ):MachineState rootProgram:=
  let x:=realValue (s.reals 4)
  let y:=realValue (s.reals 5)
  let cells:=s.naturals 35
  let a:=Function.update s.memory (s.naturals 34) (s.reals 0)
  let c:=Function.update a cells (roundBits b (x-4))
  let d:=Function.update c (cells+1) (roundBits b (x+4))
  let e:=Function.update d (cells+2) (roundBits b (y-4))
  let f:=Function.update e (cells+3) (roundBits b (y+4))
  let rr:=Function.update (Function.update s.reals 1 (roundBits b 4)) 2 (roundBits b (y+4))
  {s with pc:=99,naturals:=Function.update s.naturals 45 (cells+3),memory:=f,reals:=rr}

theorem root_tail_steps {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rootProgram) (b:ℕ) (hb:2≤b)
    (hpc:s.pc=50) (hs:s.status=.running) (hp:s.precision=some b)
    (hz:s.naturals 40=0) (ho:s.naturals 41=1):
    runFrom rootProgram A tape s 17=rootTail s b:=by
  have four:realValue (roundBits b 4)=4:=by
    convert roundBits_exact_powerTwo b hb 2 using 1 <;> norm_num
  apply root_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hz,ho,root_code_50,
    root_code_10,root_code_11,root_code_12,root_code_13,root_code_14,root_code_15,
    root_code_16,root_code_17,root_code_18,root_code_19,root_code_20,root_code_21,
    root_code_22,root_code_23,root_code_24,root_code_25,root_constant_four,
    rootTail,naturalOperation,realOperation,four,Function.update_apply,Nat.add_assoc]

theorem root_tail_context (s:MachineState rootProgram) (b n basis markers cells:ℕ)
    (ax ay:BinaryFloat) (h:RootContext s b n basis markers cells ax ay):
    RootContext (rootTail s b) b n basis markers cells ax ay:=by
  constructor <;> simp [rootTail,h.status,h.precision,h.order,h.basis,h.markers,h.cells,
    h.alphaX,h.alphaY,h.zero,h.one,h.two]

theorem root_tail_memory_outside (s:MachineState rootProgram) (b markers cells a:ℕ)
    (hm:s.naturals 34=markers) (hc:s.naturals 35=cells)
    (ha:a≠markers) (hb:a<cells ∨ cells+4≤a):
    (rootTail s b).memory a=s.memory a:=by
  have h0:a≠cells:=by omega
  have h1:a≠cells+1:=by omega
  have h2:a≠cells+2:=by omega
  have h3:a≠cells+3:=by omega
  simp [rootTail,hm,hc,Function.update_apply,ha,h0,h1,h2,h3]

theorem root_tail_cells (s:MachineState rootProgram) (b cells:ℕ)
    (hc:s.naturals 35=cells):
    (rootTail s b).memory cells=roundBits b (realValue (s.reals 4)-4) ∧
      (rootTail s b).memory (cells+1)=roundBits b (realValue (s.reals 4)+4) ∧
      (rootTail s b).memory (cells+2)=roundBits b (realValue (s.reals 5)-4) ∧
      (rootTail s b).memory (cells+3)=roundBits b (realValue (s.reals 5)+4):=by
  simp [rootTail,hc,Function.update_apply]

theorem root_tail_marker (s:MachineState rootProgram) (b markers cells:ℕ)
    (hm:s.naturals 34=markers) (hc:s.naturals 35=cells)
    (hsep:markers<cells ∨ cells+4≤markers):
    (rootTail s b).memory markers=s.reals 0:=by
  have h0:markers≠cells:=by omega
  have h1:markers≠cells+1:=by omega
  have h2:markers≠cells+2:=by omega
  have h3:markers≠cells+3:=by omega
  simp [rootTail,hm,hc,Function.update_apply,h0,h1,h2,h3]

end SchurFormal.RootInitializationVM
