module

public import Schur.QRNormalizeExecution
public import Schur.HouseholderRounded

public section
namespace SchurFormal.QRNormalizeVM
open SchurFormal.Operational
open WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem normalize_after_memory_frame (s : MachineState normalizeProgram)
    (b src dst k a : ℕ) (ha : ∀ j<k,a≠dst+2*j ∧ a≠dst+2*j+1) :
    (normalizeAfter b src dst 0 s k).memory a=s.memory a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ha k (by omega)
    have hp := ih (fun j hj => ha j (by omega))
    simpa [normalizeAfter,normalizeIteration,hk.1,hk.2] using hp

theorem normalize_after_future (s : MachineState normalizeProgram)
    (b base k j c : ℕ) (hk : k≤j) (hc : c<2) :
    (normalizeAfter b base base 0 s k).memory (base+2*j+c)=s.memory (base+2*j+c) := by
  apply normalize_after_memory_frame
  intro l hl
  constructor <;> omega

theorem normalize_after_destination (s : MachineState normalizeProgram)
    (b base k : ℕ) :
    ∀ j<k,
      normalizeComplexAt (normalizeAfter b base base 0 s k).memory base j =
        roundComplex b (normalizeComplexAt s.memory base j/(realValue (s.reals 2) : ℂ)) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    by_cases hjk : j=k
    · subst j
      change normalizeComplexAt (normalizeIteration _ b base base (0+k)).memory base k = _
      rw [show 0+k=k by omega,normalize_iteration_value,
        (normalize_after_metadata s b base base 0 k).2.2]
      have hc : normalizeComplexAt (normalizeAfter b base base 0 s k).memory base k =
          normalizeComplexAt s.memory base k := by
        apply Complex.ext
        · simpa [normalizeComplexAt] using congrArg realValue
            (normalize_after_future s b base k k 0 le_rfl (by omega))
        · simpa [normalizeComplexAt] using congrArg realValue
            (normalize_after_future s b base k k 1 le_rfl (by omega))
      rw [hc]
    · have hp := ih j (by omega)
      have h00 : base+2*j≠base+2*k := by omega
      have h01 : base+2*j≠base+2*k+1 := by omega
      have h10 : base+2*j+1≠base+2*k := by omega
      have h11 : base+2*j+1≠base+2*k+1 := by omega
      simpa [normalizeAfter,normalizeIteration,normalizeComplexAt,
        h00,h01,h10,h11,Ne.symm h00,Ne.symm h01,Ne.symm h10,Ne.symm h11,hjk] using hp

theorem normalize_entry_value {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width base : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=base) (hdst : s.naturals 5=base)
    (hd : realValue (s.reals 2)≠0) (j : ℕ) (hj : j<width) :
    normalizeComplexAt (runFrom normalizeProgram A tape s (14*width+7)).memory base j =
      roundComplex b (normalizeComplexAt s.memory base j/(realValue (s.reals 2) : ℂ)) := by
  rw [normalize_entry_steps A tape s b width base base hpc hs hp hw hsrc hdst hd]
  have hh := normalize_after_destination (normalizeInitialize s b) b base width j hj
  simpa [normalizeInitialize,normalizeComplexAt,normalizeReturn] using hh

theorem normalize_entry_memory_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width src dst : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src) (hdst : s.naturals 5=dst)
    (hd : realValue (s.reals 2)≠0)
    (a : ℕ) (ha : ∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) :
    (runFrom normalizeProgram A tape s (14*width+7)).memory a=s.memory a := by
  rw [normalize_entry_steps A tape s b width src dst hpc hs hp hw hsrc hdst hd]
  exact normalize_after_memory_frame (normalizeInitialize s b) b src dst width a ha

@[expose] noncomputable def normalizeBufferVector (width : ℕ)
    (memory : ℕ → BinaryFloat) (base : ℕ) : EuclideanSpace ℂ (Fin width) :=
  toLp 2 (fun j => normalizeComplexAt memory base j.val)

theorem normalize_entry_vector {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width base : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=base) (hdst : s.naturals 5=base)
    (hd : realValue (s.reals 2)≠0)
    (hnorm : realValue (s.reals 2)=
      qrRoundedNorm b (List.ofFn (ofLp (normalizeBufferVector width s.memory base)))) :
    normalizeBufferVector width
      (runFrom normalizeProgram A tape s (14*width+7)).memory base =
      qrRoundedNormalize b (normalizeBufferVector width s.memory base) := by
  ext j
  have hv := normalize_entry_value A tape s b width base hpc hs hp hw hsrc hdst hd j.val j.isLt
  rw [hnorm] at hv
  simpa [normalizeBufferVector,qrRoundedNormalize,qrRoundVector,div_eq_mul_inv,mul_comm] using hv

end SchurFormal.QRNormalizeVM
