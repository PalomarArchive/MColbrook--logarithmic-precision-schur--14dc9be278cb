module
public import Schur.QRFactorTailPrepare
public import Schur.QRFactorTwoMatrices
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.QRUnitVM SchurFormal.QRAxpyVM SchurFormal.QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

structure FactorSourceStepReturn (initial current : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ) (k : Fin width) : Prop where
  context : FactorContext current b width input rbase ubase scratch
  storage : StorageInvariant current
  pc : current.pc=190
  leading : current.naturals 53=k.val+1
  bits : current.usedBits=initial.usedBits
  rMatrix : factorMemoryMatrix width current.memory rbase=
    qrRoundedRStep b k (factorMemoryMatrix width initial.memory rbase)
  uMatrix : factorMemoryMatrix width current.memory ubase=
    qrRoundedHouseholderMatrixApply b k
      (qrTailPart k (qrColumn (factorMemoryMatrix width initial.memory rbase) k))
      (factorMemoryMatrix width initial.memory ubase)
  memory : ∀ a,(a<rbase ∨ rbase+2*width*width≤a) →
    (a<ubase ∨ ubase+2*width*width≤a) → FactorScratchOutside width scratch a →
    current.memory a=initial.memory a

theorem factor_reflector_step {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width input rbase ubase scratch : ℕ) (k : Fin width)
    (hb : 2≤b) (hm : 1≤width)
    (hru : rbase+2*width*width≤ubase)
    (hus : ubase+2*width*width+2*width≤scratch)
    (hsmall : (width : ℝ)*roundingUnit b≤1/128)
    (hc : FactorContext s b width input rbase ubase scratch)
    (hi : StorageInvariant s) (hpc : s.pc=190) (hk : s.naturals 53=k.val) :
    ∃ steps≤1024*(width+1)^2,
      FactorSourceStepReturn s (runFrom factorProgram A tape s steps)
        b width input rbase ubase scratch k := by
  let pt := 24*width+8*k.val+28
  let p := runFrom factorProgram A tape s pt
  have hp := factor_prepare_unit A tape s b width input rbase ubase scratch k hc hi hpc hk
    (by omega) (by omega)
  have disjoint : QRReverseVM.ReverseBuffersDisjoint width scratch 2 (factorWBase width scratch) 2 := by
    intro i hi j hj c c' hc hc'
    unfold factorWBase
    omega
  obtain ⟨ut,hut,hq⟩ := factor_unit_call A tape p b width scratch (factorWBase width scratch) k hb
    hp.pc hp.context.status hp.context.precision hp.input16 hp.input17 hp.input18 hp.input19
    disjoint hp.storage hsmall
  let q := runFrom factorProgram A tape p ut
  have cq : FactorContext q b width input rbase ubase scratch :=
    factor_context_call p q b width input rbase ubase scratch hp.context hq.1
  have iq : StorageInvariant q := runFrom_storageInvariant factorProgram A tape p hp.storage ut
  have qk : q.naturals 53=k.val := (hq.1.naturals 53 (by decide)).trans hp.leading
  let x := qrTailPart k (qrColumn (factorMemoryMatrix width s.memory rbase) k)
  have qw : axpyBufferVector width q.memory (factorWBase width scratch) 2=
      qrRoundedHouseholderUnit b k x := by
    have hv := hq.2.2.2.1
    rw [hp.vector] at hv
    exact hv
  have outsideW (a : ℕ) (ha : a<factorWBase width scratch ∨
      factorWBase width scratch+2*width≤a) : q.memory a=p.memory a := by
    apply hq.2.2.2.2 a
    intro j hj
    constructor <;> unfold factorWBase at * <;> omega
  have qR : factorMemoryMatrix width q.memory rbase=factorMemoryMatrix width s.memory rbase := by
    have keep : factorMemoryMatrix width q.memory rbase=factorMemoryMatrix width p.memory rbase := by
      apply factor_matrix_of_memory_eq
      intro a hlo hhi
      apply outsideW a (Or.inl _)
      unfold factorWBase
      omega
    exact keep.trans hp.rMatrix
  have qU : factorMemoryMatrix width q.memory ubase=factorMemoryMatrix width s.memory ubase := by
    have keep : factorMemoryMatrix width q.memory ubase=factorMemoryMatrix width p.memory ubase := by
      apply factor_matrix_of_memory_eq
      intro a hlo hhi
      apply outsideW a (Or.inl _)
      unfold factorWBase
      omega
    exact keep.trans hp.uMatrix
  let rt := 218*width^2+184*width+4*k.val+60
  let out := runFrom factorProgram A tape q rt
  have ho := factor_after_unit A tape q b width input rbase ubase scratch k.val hb hm k.isLt
    hru hus cq iq hq.2.1 hq.2.2.1 qk
  have fits := runFrom_storageFits factorProgram A tape q iq 0 b cq.precision
  have rValue : factorMemoryMatrix width out.memory rbase=
      qrRoundedRStep b k (factorMemoryMatrix width s.memory rbase) := by
    have hv := ho.rMatrix
    rw [qw,factor_reflect_eq_source b hb k x q.memory rbase fits.2.2,qR] at hv
    exact hv
  have uValue : factorMemoryMatrix width out.memory ubase=
      qrRoundedHouseholderMatrixApply b k x (factorMemoryMatrix width s.memory ubase) := by
    have hv := ho.uMatrix
    rw [qw,factor_reflect_eq_source b hb k x q.memory ubase fits.2.2,qU] at hv
    exact hv
  have frame (a : ℕ) (hr : a<rbase ∨ rbase+2*width*width≤a)
      (hu : a<ubase ∨ ubase+2*width*width≤a) (hscratch : FactorScratchOutside width scratch a) :
      out.memory a=s.memory a := by
    have hx : a<scratch ∨ scratch+2*width≤a := by
      unfold FactorScratchOutside at hscratch
      rcases hscratch with h | h
      · exact Or.inl h
      · right
        unfold applyWorkspaceEnd applyOutBase applyRightBase factorApplyWork at h
        omega
    have hw : a<factorWBase width scratch ∨ factorWBase width scratch+2*width≤a := by
      unfold FactorScratchOutside at hscratch
      rcases hscratch with h | h
      · left;unfold factorWBase;omega
      · right
        unfold applyWorkspaceEnd applyOutBase applyRightBase factorApplyWork at h
        unfold factorWBase
        omega
    exact (ho.memory a hr hu hscratch).trans ((outsideW a hw).trans (hp.memory a hx))
  have exec : runFrom factorProgram A tape s (pt+(ut+rt))=out := by
    rw [Operational.runFrom_add,Operational.runFrom_add]
  have bound : pt+(ut+rt)≤1024*(width+1)^2 := by
    dsimp [pt,rt]
    have hkv := k.isLt
    nlinarith
  refine ⟨pt+(ut+rt),bound,?_⟩
  rw [exec]
  exact ⟨ho.context,ho.storage,ho.pc,ho.leading,
    ho.bits.trans (hq.1.usedBits.trans hp.bits),rValue,uValue,frame⟩

end SchurFormal.QRFactorVM
