module
public import Schur.QRFactorColumns
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.QRAxpyVM SchurFormal.QRApplyVM WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem factor_reflect_eq_source (b : ℕ) (hb : 2≤b) {width : ℕ}
    (k : Fin width) (x : EuclideanSpace ℂ (Fin width))
    (memory : ℕ→BinaryFloat) (base : ℕ) (hfit : ∀ a,fitsPrecision b (memory a)) :
    factorReflectMatrix b (qrRoundedHouseholderUnit b k x) (factorMemoryMatrix width memory base)=
      qrRoundedHouseholderMatrixApply b k x (factorMemoryMatrix width memory base) := by
  by_cases hn : qrRoundedNorm b (List.ofFn (ofLp x))=0
  · have hz : qrRoundedHouseholderUnit b k x=0 := by simp [qrRoundedHouseholderUnit,hn]
    ext i j
    have hv := reflector_zero_buffer b hb width (base+2*j.val) (2*width) memory
      (fun _ _ => ⟨hfit _,hfit _⟩)
    rw [factor_column_vector] at hv
    change qrRoundedReflectorApply b (qrRoundedHouseholderUnit b k x)
      (qrColumn (factorMemoryMatrix width memory base) j) i=
      qrRoundedHouseholderApply b k x (qrColumn (factorMemoryMatrix width memory base) j) i
    rw [hz,hv]
    simp only [qrRoundedHouseholderApply,hn,ite_true]
  · ext i j
    simp only [factorReflectMatrix,qrRoundedHouseholderMatrixApply,qrRoundedHouseholderApply,
      ite_eq_right hn]

theorem factor_columns_value {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width input rbase ubase scratch base : ℕ)
    (hb : 2≤b) (hm : 1≤width) (hbase : base+2*width*width+2*width≤scratch)
    (h : FactorColumnReady s b width input rbase ubase scratch base 0) :
    let q := runFrom factorProgram A tape s ((104*width+86)*width)
    FactorColumnsInvariant s q b width input rbase ubase scratch base width ∧
      factorMemoryMatrix width q.memory base=
        factorReflectMatrix b (axpyBufferVector width s.memory (factorWBase width scratch) 2)
          (factorMemoryMatrix width s.memory base) := by
  have hq := factor_columns_run A tape s s b width input rbase ubase scratch base 0 width
    hb hm hbase (by omega) (factor_columns_initial s b width input rbase ubase scratch base h)
  have heq :
      factorMemoryMatrix width (runFrom factorProgram A tape s ((104*width+86)*width)).memory base=
        factorReflectMatrix b (axpyBufferVector width s.memory (factorWBase width scratch) 2)
          (factorMemoryMatrix width s.memory base) := by
    ext i j
    exact (hq.matrix i j).trans (ite_eq_left (by simpa only [Nat.zero_add] using j.isLt))
  exact ⟨by simpa only [Nat.zero_add] using hq,heq⟩

end SchurFormal.QRFactorVM
