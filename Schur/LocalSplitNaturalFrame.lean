module
public import Schur.LocalSplitProgram
public import Schur.FiniteBlockNaturalFrame
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

@[expose] def ProtectedSplitNatural (r : Fin 192) : Prop :=
  128≤r.val ∧ r.val≤143 ∧ r.val≠132 ∧ r.val≠133 ∧ r.val≠134 ∧ r.val≠135

theorem split_blocks_natural_low (block : FiniteBlock splitShape) (hb : block∈splitBlocks)
    (i : Fin (block.source.extraNaturals+3)) : (block.naturals i).val<128 := by
  simp only [splitBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 0+i.val<128
    have hi : i.val<14 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<128 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<8 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<9 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<12 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<12 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<10 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<11 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<64 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<8 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<20 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<10 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<16 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<10 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<64 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<10 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<10 := i.isLt
    omega
  · change 0+i.val<128
    have hi : i.val<14 := i.isLt
    omega

theorem split_protected_natural_code (r : Fin 192) (hr : ProtectedSplitNatural r) (pc : Fin 6000) :
    ¬writesNatural (splitProgram.code pc) r := by
  apply linkedCode_no_natural_write splitFallback splitBlocks r
  · intro p
    rcases hr with ⟨hlo,hhi,h132,h133,h134,h135⟩
    unfold splitFallback
    split <;> simp only [writesNatural,not_false_eq_true]
    all_goals intro heq
    all_goals have hv := congrArg Fin.val heq
    all_goals norm_num at hv
    all_goals omega
  · intro block hb i heq
    have low:=split_blocks_natural_low block hb i
    have hv:=congrArg Fin.val heq
    have hi:=hr.1
    omega

theorem split_protected_natural_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (steps : ℕ) (r : Fin 192) (hr : ProtectedSplitNatural r) :
    (runFrom splitProgram A tape s steps).naturals r=s.naturals r :=
  runFrom_natural_frame A tape s r steps (fun _ _=>split_protected_natural_code r hr _)

#print axioms split_blocks_natural_low
#print axioms split_protected_natural_code
#print axioms split_protected_natural_frame
end SchurFormal.LocalSplitVM
