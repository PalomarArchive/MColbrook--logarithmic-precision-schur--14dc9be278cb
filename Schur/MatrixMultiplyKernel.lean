module

public import Schur.MatrixMultiplyMemory
public import Schur.MatrixMultiplication

public section

namespace SchurFormal.MultiplyVM

set_option autoImplicit false

open SchurFormal.Operational

set_option backward.isDefEq.respectTransparency false

structure KernelReady (s : MachineState multiplyProgram) (b n a c out : ℕ) : Prop where
  pc : s.pc = 0
  status : s.status = .running
  precision : s.precision = some b
  order : s.naturals 0 = n
  leftBase : s.naturals 3 = a
  rightBase : s.naturals 4 = c
  outputBase : s.naturals 5 = out

@[expose] noncomputable def memoryMatrix (n base : ℕ) (memory : ℕ → BinaryFloat) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => memoryComplex memory base n i.val j.val

theorem productEntry_eq_roundedMatrixMul {n : ℕ} (b : ℕ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    productEntry b X Y i j = roundedMatrixMul b X Y i j := rfl

theorem matrixAfter_memoryMatrix {n : ℕ} (b a c out : ℕ)
    (s : MachineState multiplyProgram) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (ha : a + 2 * n * n ≤ out) (hc : c + 2 * n * n ≤ out)
    (hleft : memoryMatrix n a s.memory = X) (hright : memoryMatrix n c s.memory = Y) :
    memoryMatrix n out (matrixAfter b n a c out s).memory = roundedMatrixMul b X Y := by
  funext i j
  exact matrixAfter_value b a c out s X Y ha hc
    (fun u v => congrFun (congrFun hleft u) v)
    (fun u v => congrFun (congrFun hright u) v) i j

theorem matrix_program_value {inputOrder cap n : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b a c out : ℕ) (s : MachineState multiplyProgram)
    (h : KernelReady s b n a c out) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (ha : a + 2 * n * n ≤ out) (hc : c + 2 * n * n ≤ out)
    (hleft : memoryMatrix n a s.memory = X) (hright : memoryMatrix n c s.memory = Y) :
    memoryMatrix n out
      (runFrom multiplyProgram A tape s (24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 6)).memory =
        roundedMatrixMul b X Y := by
  rw [matrix_steps A tape b n a c out s h.pc h.status h.precision h.order
    h.leftBase h.rightBase h.outputBase]
  exact matrixAfter_memoryMatrix b a c out s X Y ha hc hleft hright

theorem matrix_program_halts {inputOrder cap n : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b a c out : ℕ) (s : MachineState multiplyProgram)
    (h : KernelReady s b n a c out) :
    (runFrom multiplyProgram A tape s (24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 6)).status =
      .halted out := by
  rw [matrix_steps A tape b n a c out s h.pc h.status h.precision h.order
    h.leftBase h.rightBase h.outputBase]
  rfl

theorem matrix_program_error {inputOrder cap n : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b a c out : ℕ) (s : MachineState multiplyProgram)
    (h : KernelReady s b n a c out) (hn : 1 ≤ n) (hb : 2 ≤ b)
    (X Y : Matrix (Fin n) (Fin n) ℂ)
    (ha : a + 2 * n * n ≤ out) (hc : c + 2 * n * n ≤ out)
    (hleft : memoryMatrix n a s.memory = X) (hright : memoryMatrix n c s.memory = Y)
    (hq : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm
      (memoryMatrix n out
        (runFrom multiplyProgram A tape s (24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 6)).memory
        - X * Y) ≤
      (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b * spectralNorm X * spectralNorm Y := by
  rw [matrix_program_value A tape b a c out s h X Y ha hc hleft hright]
  exact matrixMultiplicationKernelBound hn b hb X Y hq

end SchurFormal.MultiplyVM
