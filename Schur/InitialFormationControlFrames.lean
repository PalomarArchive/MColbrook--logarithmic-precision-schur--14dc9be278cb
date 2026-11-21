module
public import Schur.InitialFormationFrames
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem formation_sample_start_frame (s : MachineState formationProgram) (hs : s.status=.running) :
    FormationCallFrame s (formationSampleStart s) := by
  refine ⟨hs,rfl,?_,?_⟩
  · intro r hr
    have low (k : Fin 192) (hk : k.val<128) : r≠k:=by
      intro eq
      have hv:=congrArg Fin.val eq
      omega
    simp [formationSampleStart,low 3 (by decide),low 4 (by decide),low 5 (by decide),
      low 6 (by decide),low 7 (by decide),low 8 (by decide),low 9 (by decide)]
  · intro r hr
    have low (k : Fin 64) (hk : k.val<32) : r≠k:=by
      intro eq
      have hv:=congrArg Fin.val eq
      omega
    simp [formationSampleStart,low 13 (by decide),low 22 (by decide)]

theorem formation_scale_start_frame (s : MachineState formationProgram) (hs : s.status=.running) :
    FormationCallFrame s (formationScaleStart s) := by
  refine ⟨hs,rfl,?_,?_⟩
  · intro r hr
    have low (k : Fin 192) (hk : k.val<128) : r≠k:=by
      intro eq
      have hv:=congrArg Fin.val eq
      omega
    simp [formationScaleStart,low 3 (by decide),low 4 (by decide),low 5 (by decide),low 6 (by decide)]
  · intro r hr
    have low : r≠1:=by
      intro eq
      have hv:=congrArg Fin.val eq
      change r.val=1 at hv
      omega
    simp [formationScaleStart,low]

theorem formation_add_start_frame (s : MachineState formationProgram) (hs : s.status=.running) :
    FormationCallFrame s (formationAddStart s) := by
  refine ⟨hs,rfl,?_,fun _ _=>rfl⟩
  intro r hr
  have low (k : Fin 192) (hk : k.val<128) : r≠k:=by
    intro eq
    have hv:=congrArg Fin.val eq
    omega
  simp [formationAddStart,low 3 (by decide),low 4 (by decide),low 5 (by decide),low 6 (by decide)]

theorem formation_memory_matrix_preserved {n : ℕ}
    (before after : ℕ→BinaryFloat) (base target count : ℕ)
    (hMemory : ∀a,a<target ∨ target+count≤a → after a=before a)
    (hsep : base+2*n*n≤target ∨ target+count≤base) (i j : Fin n) :
    memoryComplex after base n i.val j.val=memoryComplex before base n i.val j.val := by
  have bounds:=address_bounds (base:=base) i.isLt j.isLt
  have h0 : after (address base n i.val j.val)=before (address base n i.val j.val):=by
    apply hMemory
    rcases hsep with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have h1 : after (address base n i.val j.val+1)=before (address base n i.val j.val+1):=by
    apply hMemory
    rcases hsep with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  simp only [memoryComplex,h0,h1]

end SchurFormal.InitialFormationVM
