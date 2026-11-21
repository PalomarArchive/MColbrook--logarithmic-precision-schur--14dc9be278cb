module
public import Schur.FiniteBlockExecution
public import Mathlib.Data.Fintype.EquivFin
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

@[expose] def familyRealCount {k:ℕ} (sources:Fin k→Program):ℕ:=∑i,(sources i).realRegisters
@[expose] def familyNaturalCount {k:ℕ} (sources:Fin k→Program):ℕ:=∑i,((sources i).extraNaturals+3)
@[expose] def familyLabelWidth {k:ℕ} (sources:Fin k→Program):ℕ:=1+∑i,((sources i).extraLabels+1)
@[expose] def familyShape {k:ℕ} (sources:Fin k→Program):ProgramShape:=
  ⟨familyRealCount sources+512,familyNaturalCount sources+2048,
    1024+k*familyLabelWidth sources,Fintype.card (Sigma (fun i:Fin k=>Fin (sources i).literals))⟩

@[expose] noncomputable def familyLiteralMap {k:ℕ} (sources:Fin k→Program) (i:Fin k):
    Fin (sources i).literals ↪ Fin (familyShape sources).literals where
  toFun j:=Fintype.equivFin (Sigma (fun i:Fin k=>Fin (sources i).literals)) ⟨i,j⟩
  inj' a b h:=by
    have he:Sigma.mk i a=Sigma.mk i b:= (Fintype.equivFin (Sigma (fun i:Fin k=>Fin (sources i).literals))).injective h
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

@[expose] noncomputable def familyConstants {k:ℕ} (sources:Fin k→Program)
    (j:Fin (familyShape sources).literals):ℚ:=
  let entry:=(Fintype.equivFin (Sigma (fun i:Fin k=>Fin (sources i).literals))).symm j
  (sources entry.1).constants entry.2

theorem family_literal_constants {k:ℕ} (sources:Fin k→Program) (i:Fin k)
    (j:Fin (sources i).literals):
    familyConstants sources (familyLiteralMap sources i j)=(sources i).constants j:=by
  change (sources (((Fintype.equivFin (Sigma (fun t:Fin k=>Fin (sources t).literals))).symm
      ((Fintype.equivFin (Sigma (fun t:Fin k=>Fin (sources t).literals))) ⟨i,j⟩)).1)).constants
    (((Fintype.equivFin (Sigma (fun t:Fin k=>Fin (sources t).literals))).symm
      ((Fintype.equivFin (Sigma (fun t:Fin k=>Fin (sources t).literals))) ⟨i,j⟩)).2)=_
  rw [Equiv.symm_apply_apply]

theorem family_real_fits {k:ℕ} (sources:Fin k→Program) (i:Fin k):
    (sources i).realRegisters≤(familyShape sources).realRegisters:=by
  have h:(sources i).realRegisters≤familyRealCount sources:=
    Finset.single_le_sum (f:=fun j:Fin k=>(sources j).realRegisters) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  change (sources i).realRegisters≤familyRealCount sources+512
  omega

theorem family_natural_fits {k:ℕ} (sources:Fin k→Program) (i:Fin k):
    (sources i).extraNaturals+3≤(familyShape sources).extraNaturals+3:=by
  have h:(sources i).extraNaturals+3≤familyNaturalCount sources:=
    Finset.single_le_sum (f:=fun j:Fin k=>(sources j).extraNaturals+3) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  change (sources i).extraNaturals+3≤familyNaturalCount sources+2048+3
  omega

theorem family_label_width {k:ℕ} (sources:Fin k→Program) (i:Fin k):
    (sources i).extraLabels+1<familyLabelWidth sources:=by
  have h:(sources i).extraLabels+1≤∑j,((sources j).extraLabels+1):=
    Finset.single_le_sum (f:=fun j:Fin k=>(sources j).extraLabels+1) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  change (sources i).extraLabels+1<1+∑j,((sources j).extraLabels+1)
  omega

@[expose] def familyLabelStart {k:ℕ} (sources:Fin k→Program) (i:Fin k):ℕ:=
  1024+i.val*familyLabelWidth sources

theorem family_label_fits {k:ℕ} (sources:Fin k→Program) (i:Fin k):
    familyLabelStart sources i+((sources i).extraLabels+1)≤(familyShape sources).extraLabels+1:=by
  have hw:=family_label_width sources i
  have hi:=i.isLt
  have hmul:=Nat.mul_le_mul_right (familyLabelWidth sources) (show i.val+1≤k by omega)
  change 1024+i.val*familyLabelWidth sources+((sources i).extraLabels+1)≤1024+k*familyLabelWidth sources+1
  nlinarith

@[expose] noncomputable def familyBlock {k:ℕ} (sources:Fin k→Program) (i:Fin k)
    (ret:Fin ((sources i).extraLabels+1)) (base:Fin ((sources i).extraNaturals+3))
    (hret:(sources i).code ret=.halt base) (next:Fin ((familyShape sources).extraLabels+1)):
    FiniteBlock (familyShape sources) where
  source:=sources i
  reals:=labelOffset 0 (by have:=family_real_fits sources i;omega)
  naturals:=labelOffset 0 (by have:=family_natural_fits sources i;omega)
  labels:=labelOffset (familyLabelStart sources i) (family_label_fits sources i)
  literals:=familyLiteralMap sources i
  returnLabel:=ret
  returnBase:=base
  returnCode:=hret
  continuation:=next

theorem family_blocks_disjoint {k:ℕ} (sources:Fin k→Program) (i j:Fin k) (hij:i≠j)
    (ri:Fin ((sources i).extraLabels+1)) (rj:Fin ((sources j).extraLabels+1)):
    familyLabelStart sources i+ri.val≠familyLabelStart sources j+rj.val:=by
  have hi:=ri.isLt
  have hj:=rj.isLt
  have wi:=family_label_width sources i
  have wj:=family_label_width sources j
  have ne:i.val≠j.val:=by intro h;exact hij (Fin.ext h)
  unfold familyLabelStart
  rcases lt_or_gt_of_ne ne with h|h
  · have hm:=Nat.mul_le_mul_right (familyLabelWidth sources) (show i.val+1≤j.val by omega)
    nlinarith
  · have hm:=Nat.mul_le_mul_right (familyLabelWidth sources) (show (j.val+1:ℕ) ≤ i.val by omega)
    nlinarith

end SchurFormal.Operational
