module
public import Schur.RootInitializationProgram
public import Schur.QRSubroutineCall
public import Schur.ScalarExecutionFrame
public section
namespace SchurFormal.RootInitializationVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
local instance (pc:Fin 100):Decidable (RootControl pc):=by unfold RootControl;infer_instance

@[expose] noncomputable def rootPrepare (s:MachineState rootProgram) (b:ℕ):MachineState rootProgram:=
  let a:=Function.update s.naturals 40 0
  let c:=Function.update a 41 1
  let d:=Function.update c 42 2
  let e:=Function.update d 3 (s.naturals 32)
  let f:=Function.update e 4 (s.naturals 33)
  let g:=Function.update f 44 (s.naturals 32+1)
  let h:=Function.update g 5 (2*(s.naturals 32+1))
  {s with pc:=40,naturals:=h,reals:=Function.update s.reals 0 (roundBits b 1)}

structure RootContext (s:MachineState rootProgram) (b n basis markers cells:ℕ)
    (ax ay:BinaryFloat):Prop where
  status:s.status=.running
  precision:s.precision=some b
  order:s.naturals 32=n
  basis:s.naturals 33=basis
  markers:s.naturals 34=markers
  cells:s.naturals 35=cells
  alphaX:s.reals 4=ax
  alphaY:s.reals 5=ay
  zero:s.naturals 40=0
  one:s.naturals 41=1
  two:s.naturals 42=2

theorem root_prepare_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rootProgram) (b:ℕ) (hpc:s.pc=0) (hs:s.status=.running)
    (hp:s.precision=some b):
    runFrom rootProgram A tape s 8=rootPrepare s b:=by
  have c0:=root_control_code 0 (by decide)
  have c1:=root_control_code 1 (by decide)
  have c2:=root_control_code 2 (by decide)
  have c3:=root_control_code 3 (by decide)
  have c4:=root_control_code 4 (by decide)
  have c5:=root_control_code 5 (by decide)
  have c6:=root_control_code 6 (by decide)
  have c7:=root_control_code 7 (by decide)
  apply root_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,c0,c1,c2,c3,c4,c5,c6,c7,rootFallback,
    root_constant_one,rootPrepare,naturalOperation,Nat.mul_comm]

theorem root_prepare_context (s:MachineState rootProgram) (b n basis markers cells:ℕ)
    (ax ay:BinaryFloat) (hs:s.status=.running) (hp:s.precision=some b)
    (hn:s.naturals 32=n) (hb:s.naturals 33=basis) (hm:s.naturals 34=markers)
    (hc:s.naturals 35=cells) (hx:s.reals 4=ax) (hy:s.reals 5=ay):
    RootContext (rootPrepare s b) b n basis markers cells ax ay:=by
  constructor <;> simp [rootPrepare,hs,hp,hn,hb,hm,hc,hx,hy]

theorem root_diagonal_call {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rootProgram) (b n basis markers cells:ℕ) (ax ay:BinaryFloat)
    (hpc:s.pc=40) (h:RootContext s b n basis markers cells ax ay)
    (hcount:s.naturals 3=n) (hbase:s.naturals 4=basis) (hstride:s.naturals 5=2*(n+1)):
    let out:=runFrom rootProgram A tape s (5*n+3)
    RootContext out b n basis markers cells ax ay ∧ out.pc=50 ∧
      out.usedBits=s.usedBits ∧ out.reals 0=s.reals 0 ∧
      ∀a,out.memory a=(if ∃i,i<n ∧ a=basis+2*(n+1)*i then s.reals 0 else s.memory a):=by
  let e:=rootDiagonalEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  have he:=StridedFillVM.fill_steps A tape src n basis (2*(n+1)) rfl h.status hcount hbase hstride
  have hm:=StridedFillVM.fillAfter_frame src n basis (2*(n+1))
  have hf:=kernel_subroutine_call e 10 4 rfl (fun _ h=>h) A tape s (5*n+3) hpc
    (by dsimp only;rw [he];exact ⟨hm.1,hm.2.2.2.trans h.status⟩)
  let out:=runFrom rootProgram A tape s (5*n+3)
  have nat (r:Fin 64) (hr:32≤r.val):out.naturals r=s.naturals r:=by
    apply hf.2.2.2.2.2.2.2.2
    intro i hi
    have hi':0+i.val=r.val:=congrArg Fin.val hi
    have:=i.isLt
    change i.val<9 at this
    omega
  have real (r:Fin 8):out.reals r=s.reals r:=by
    have eReal:=hf.2.2.2.2.2.1 (0:Fin 1)
    have keep:(runFrom StridedFillVM.stridedFillProgram A tape src (5*n+3)).reals 0=src.reals 0:=by
      apply runFrom_real_frame
      intro j hj
      generalize (runFrom StridedFillVM.stridedFillProgram A tape src j).pc=pc
      fin_cases pc <;> simp [StridedFillVM.stridedFillProgram,writesReal]
    rw [keep] at eReal
    by_cases hr:r=0
    · subst r
      exact eReal
    · apply hf.2.2.2.2.2.2.2.1
      intro i hi
      have hi0:i=0:=by
        apply Fin.ext
        have hi1:i.val<1:=i.isLt
        simp only [Fin.val_zero]
        omega
      subst i
      exact hr hi.symm
  have prec:out.precision=some b:=by rw [hf.2.2.2.1,he,hm.2.1];exact h.precision
  have bits:out.usedBits=s.usedBits:=by rw [hf.2.2.2.2.1,he,hm.2.2.1];rfl
  refine ⟨⟨hf.2.1,prec,(nat 32 (by decide)).trans h.order,
    (nat 33 (by decide)).trans h.basis,(nat 34 (by decide)).trans h.markers,
    (nat 35 (by decide)).trans h.cells,(real 4).trans h.alphaX,(real 5).trans h.alphaY,
    (nat 40 (by decide)).trans h.zero,(nat 41 (by decide)).trans h.one,(nat 42 (by decide)).trans h.two⟩,
    hf.1,bits,real 0,?_⟩
  intro a
  rw [hf.2.2.1,StridedFillVM.fill_program_memory A tape src n basis (2*(n+1)) rfl h.status hcount hbase hstride a]
  rfl

end SchurFormal.RootInitializationVM
