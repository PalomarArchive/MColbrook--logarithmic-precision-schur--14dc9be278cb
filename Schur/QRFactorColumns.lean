module
public import Schur.QRFactorColumnMemory
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.QRApplyVM SchurFormal.QRAxpyVM
open SchurFormal.MultiplyVM WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 65536

@[expose] noncomputable def factorReflectMatrix (b : ℕ) {width : ℕ}
    (w : EuclideanSpace ℂ (Fin width)) (C : Matrix (Fin width) (Fin width) ℂ) :
    Matrix (Fin width) (Fin width) ℂ :=
  fun i j => qrRoundedReflectorApply b w (qrColumn C j) i

structure FactorColumnsInvariant (initial current : MachineState factorProgram)
    (b width input rbase ubase scratch base count : ℕ) : Prop where
  ready : FactorColumnReady current b width input rbase ubase scratch base count
  bits : current.usedBits=initial.usedBits
  naturals : ∀ r : Fin 64,48≤r.val → r≠54 → current.naturals r=initial.naturals r
  wVector : axpyBufferVector width current.memory (factorWBase width scratch) 2=
    axpyBufferVector width initial.memory (factorWBase width scratch) 2
  matrix : ∀ i j : Fin width,factorMemoryMatrix width current.memory base i j=
    if j.val<count then
      factorReflectMatrix b (axpyBufferVector width initial.memory (factorWBase width scratch) 2)
        (factorMemoryMatrix width initial.memory base) i j
    else factorMemoryMatrix width initial.memory base i j
  memory : ∀ a,(a<base ∨ base+2*width*width≤a) →
    (a<factorApplyWork width scratch ∨
      applyWorkspaceEnd width (factorApplyWork width scratch)≤a) →
    current.memory a=initial.memory a

theorem factor_columns_initial (s : MachineState factorProgram)
    (b width input rbase ubase scratch base : ℕ)
    (h : FactorColumnReady s b width input rbase ubase scratch base 0) :
    FactorColumnsInvariant s s b width input rbase ubase scratch base 0 :=
  ⟨h,rfl,fun _ _ _ => rfl,rfl,fun _ _ => by simp,fun _ _ _ => rfl⟩

theorem factor_columns_step {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (initial s : MachineState factorProgram) (b width input rbase ubase scratch base count : ℕ)
    (hb : 2≤b) (hm : 1≤width) (hbase : base+2*width*width+2*width≤scratch)
    (hc : count<width)
    (h : FactorColumnsInvariant initial s b width input rbase ubase scratch base count) :
    FactorColumnsInvariant initial (runFrom factorProgram A tape s (104*width+86))
      b width input rbase ubase scratch base (count+1) := by
  let j : Fin width := ⟨count,hc⟩
  let q := runFrom factorProgram A tape s (104*width+86)
  have hq := factor_column_body A tape s b width input rbase ubase scratch base count
    hb hc h.ready (factor_apply_layout width base scratch count hm hbase hc)
  have hwork : base+2*width*width≤factorApplyWork width scratch := by
    unfold factorApplyWork
    omega
  have hw : base+2*width*width≤factorWBase width scratch := by
    unfold factorWBase
    omega
  have hww : factorWBase width scratch+2*width≤factorApplyWork width scratch := by
    unfold factorWBase factorApplyWork
    omega
  have wkeep : axpyBufferVector width q.memory (factorWBase width scratch) 2=
      axpyBufferVector width initial.memory (factorWBase width scratch) 2 :=
    (factor_frame_w_vector width base (factorApplyWork width scratch)
      (factorWBase width scratch) s.memory q.memory j hw hww hq.2.2.2.1).trans h.wVector
  have originalColumn : qrColumn (factorMemoryMatrix width s.memory base) j=
      qrColumn (factorMemoryMatrix width initial.memory base) j := by
    ext i
    exact (h.matrix i j).trans (ite_eq_right (by simp [j]))
  have thisColumn : qrColumn (factorMemoryMatrix width q.memory base) j=
      qrRoundedReflectorApply b
        (axpyBufferVector width initial.memory (factorWBase width scratch) 2)
        (qrColumn (factorMemoryMatrix width initial.memory base) j) := by
    rw [← factor_column_vector width base q.memory j]
    have hv := hq.2.2.1
    rw [factor_column_vector width base s.memory j,h.wVector,originalColumn] at hv
    exact hv
  have matrix (i l : Fin width) :
      factorMemoryMatrix width q.memory base i l=
      if l.val<count+1 then
        factorReflectMatrix b (axpyBufferVector width initial.memory (factorWBase width scratch) 2)
          (factorMemoryMatrix width initial.memory base) i l
      else factorMemoryMatrix width initial.memory base i l := by
    by_cases hl : l=j
    · subst l
      rw [ite_eq_left (by simp [j])]
      exact congrArg (fun v : EuclideanSpace ℂ (Fin width) => v i) thisColumn
    · have neq : l.val≠count := by
        intro he
        apply hl
        exact Fin.ext he
      rw [factor_frame_other_entry width base (factorApplyWork width scratch)
        s.memory q.memory j l i hl hwork hq.2.2.2.1,h.matrix i l]
      have he : (l.val<count) ↔ (l.val<count+1) := by omega
      simp only [he]
  have memory (a : ℕ) (ha : a<base ∨ base+2*width*width≤a)
      (hscratch : a<factorApplyWork width scratch ∨
        applyWorkspaceEnd width (factorApplyWork width scratch)≤a) :
      q.memory a=initial.memory a :=
    (factor_frame_outside width base (factorApplyWork width scratch) s.memory q.memory
      j a ha hscratch hq.2.2.2.1).trans (h.memory a ha hscratch)
  exact ⟨hq.1,hq.2.1.trans h.bits,
    fun r hr hne => (hq.2.2.2.2 r hr hne).trans (h.naturals r hr hne),
    wkeep,matrix,memory⟩

theorem factor_columns_run {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (initial s : MachineState factorProgram) (b width input rbase ubase scratch base count k : ℕ)
    (hb : 2≤b) (hm : 1≤width) (hbase : base+2*width*width+2*width≤scratch)
    (hc : count+k≤width)
    (h : FactorColumnsInvariant initial s b width input rbase ubase scratch base count) :
    FactorColumnsInvariant initial (runFrom factorProgram A tape s ((104*width+86)*k))
      b width input rbase ubase scratch base (count+k) := by
  induction k generalizing s count with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,runFrom] using h
  | succ k ih =>
    rw [show (104*width+86)*(k+1)=(104*width+86)+(104*width+86)*k by ring,
      Operational.runFrom_add]
    have next := factor_columns_step A tape initial s b width input rbase ubase scratch
      base count hb hm hbase (by omega) h
    have result := ih (runFrom factorProgram A tape s (104*width+86)) (count+1) (by omega) next
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

end SchurFormal.QRFactorVM
