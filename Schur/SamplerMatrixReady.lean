module
public import Schur.SamplerMatrixControl
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

structure MatrixReady (s:MachineState matrixProgram) (start b width J ell count base used entryCap i:ℕ) : Prop where
  pc:s.pc=7
  status:s.status=.running
  precision:s.precision=some b
  sampleWidth:s.naturals 3=width
  terms:s.naturals 4=J
  cutoff:s.naturals 5=ell
  size:s.naturals 6=count
  destination:s.naturals 7=base
  oldUsed:s.naturals 8=used
  capacity:s.naturals 9=entryCap
  zero:s.naturals 10=0
  one:s.naturals 11=1
  two:s.naturals 12=2
  index:s.naturals 13=i
  flag:s.naturals 15=0
  reservation:s.naturals 16=used+count
  bits:s.usedBits=start+2*width*i
  logTwo:realValue (s.reals 13)=samplerReducedLog b J 2
  pi:realValue (s.reals 22)=samplerRoundedPi b J

theorem matrix_initialized_ready (s:MachineState matrixProgram)
    (start b width J ell count base used entryCap:ℕ)
    (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hJ:s.naturals 4=J) (hell:s.naturals 5=ell)
    (hc:s.naturals 6=count) (hbase:s.naturals 7=base)
    (hu:s.naturals 8=used) (hcap:s.naturals 9=entryCap) (hbits:s.usedBits=start)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J) :
    MatrixReady ({initialized s with pc:=7}) start b width J ell count base used entryCap 0 := by
  constructor <;> norm_num [initialized,Function.update_apply,Fin.ext_iff,
    hs,hp,hw,hJ,hell,hc,hbase,hu,hcap,hbits,h2,hpi]

theorem matrix_prepared_inputs (s:MachineState matrixProgram)
    (start b width J ell count base used entryCap i:ℕ)
    (h:MatrixReady s start b width J ell count base used entryCap i) :
    (prepared s).pc=30 ∧ (prepared s).status=.running ∧
      (prepared s).precision=some b ∧ (prepared s).naturals 52=width ∧
      (prepared s).naturals 54=ell ∧ (prepared s).naturals 53=J ∧
      (prepared s).usedBits=start+2*width*i ∧
      realValue ((prepared s).reals 13)=samplerReducedLog b J 2 ∧
      realValue ((prepared s).reals 22)=samplerRoundedPi b J := by
  norm_num [prepared,Function.update_apply,Fin.ext_iff,h.status,h.precision,h.sampleWidth,
    h.cutoff,h.terms,h.bits,h.logTwo,h.pi]

theorem matrix_prepared_natural (s:MachineState matrixProgram) (r:Fin 64) (hr:r.val<32) :
    (prepared s).naturals r=s.naturals r := by
  have h52:r≠52 := by intro he;have hv:=congrArg Fin.val he;norm_num at hv;omega
  have h53:r≠53 := by intro he;have hv:=congrArg Fin.val he;norm_num at hv;omega
  have h54:r≠54 := by intro he;have hv:=congrArg Fin.val he;norm_num at hv;omega
  simp [prepared,Function.update_apply,h52,h53,h54]

theorem matrix_stored_ready (s t:MachineState matrixProgram)
    (start b width J ell count base used entryCap i:ℕ)
    (h:MatrixReady s start b width J ell count base used entryCap i)
    (hs:t.status=.running) (hp:t.precision=some b)
    (hb:t.usedBits=start+2*width*i+2*width)
    (h2:t.reals 13=s.reals 13) (hpi:t.reals 22=s.reals 22)
    (hn:∀r:Fin 64,r.val<32 → t.naturals r=s.naturals r) :
    MatrixReady (stored t base i) start b width J ell count base used entryCap (i+1) := by
  constructor <;> norm_num [stored,Function.update_apply,Fin.ext_iff,hs,hp,hb,h2,hpi,hn,
    h.sampleWidth,h.terms,h.cutoff,h.size,h.destination,h.oldUsed,h.capacity,h.zero,
    h.one,h.two,h.index,h.flag,h.reservation,h.logTwo,h.pi]
  all_goals ring

#print axioms matrix_initialized_ready
#print axioms matrix_prepared_inputs
#print axioms matrix_prepared_natural
#print axioms matrix_stored_ready
end SchurFormal.SamplerMatrixVM
