module
public import Schur.BFSSourceLevel
public import Schur.WorkBound
public section
namespace SchurFormal.BFSLevelVM
open SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

@[expose] def sourceRepeatLevelBudget (p : Controls) (n : ℕ) : ℕ :=
  2^21*n^3*(p.newtonCount+p.wordWidth+p.seriesCount+3)

theorem positive_order_power_bounds (m : ℕ) (hm : 1≤m) :
    m≤m^3 ∧ m*m≤m^3 ∧ 1≤m^3 ∧ (m+1)^2≤4*m^3 ∧ (m+1)^3≤8*m^3 := by
  have hpos:1≤m^3:=Nat.one_le_pow _ _ hm
  have hsq:m*m≤m^3:=by nlinarith only [hm]
  have hlin:m≤m^3:=by nlinarith only [hm,hsq]
  refine ⟨hlin,hsq,hpos,?_,?_⟩
  · nlinarith only [hsq,hlin,hpos]
  · nlinarith only [hsq,hlin,hpos]

theorem parent_sweep_cubic_bound (p : Controls) (m : ℕ) (hm : 1≤m) :
    parentSweepWork p m≤2^20*(p.newtonCount+p.wordWidth+p.seriesCount+3)*m^3 := by
  have bounds:=positive_order_power_bounds m hm
  have first:=Nat.mul_le_mul_left ((p.newtonCount+2)*32768) bounds.2.2.2.2
  have second:=Nat.mul_le_mul_right (p.wordWidth+p.seriesCount+1)
    (Nat.mul_le_mul_left 1024 bounds.2.2.2.1)
  have overhead:48*m*m+18*m+229≤295*m^3:=by
    nlinarith only [bounds.1,bounds.2.1,bounds.2.2.1]
  dsimp [parentSweepWork,numericalParentWork]
  norm_num
  calc
    _≤(p.newtonCount+2)*32768*(8*m^3)+1024*(4*m^3)*(p.wordWidth+p.seriesCount+1)+295*m^3:=by
      nlinarith only [first,second,overhead]
    _=((p.newtonCount+2)*262144+4096*(p.wordWidth+p.seriesCount+1)+295)*m^3:=by ring
    _≤1048576*(p.newtonCount+p.wordWidth+p.seriesCount+3)*m^3:=by
      apply Nat.mul_le_mul_right
      omega

theorem parent_sweep_sum_bound (p : Controls) (nodes : List BlockNode)
    (positive : PositiveNodes nodes) :
    (nodes.map (fun node=>parentSweepWork p node.order)).sum≤
      (2^20*(p.newtonCount+p.wordWidth+p.seriesCount+3))*
        (nodes.map (fun node=>node.order^3)).sum := by
  induction nodes with
  | nil => simp
  | cons node rest ih =>
    have hn:1≤node.order:=positive node (by simp)
    have ht:PositiveNodes rest:=fun child hc=>positive child (by simp [hc])
    have first:=parent_sweep_cubic_bound p node.order hn
    have tail:=ih ht
    simp only [List.map_cons,List.sum_cons]
    calc
      _≤(2^20*(p.newtonCount+p.wordWidth+p.seriesCount+3))*node.order^3+
          (2^20*(p.newtonCount+p.wordWidth+p.seriesCount+3))*(rest.map (fun node=>node.order^3)).sum:=
        Nat.add_le_add first tail
      _=_:=by ring

theorem source_level_work_bound (p : Controls) (n : ℕ) (hn : 1≤n)
    (nodes : List BlockNode) (positive : PositiveNodes nodes)
    (total : (nodes.map BlockNode.order).sum=n) :
    sourceLevelWork p n nodes+7≤sourceRepeatLevelBudget p n := by
  have powers:=positive_order_power_bounds n hn
  have cubes:=SchurFormal.cubicPartitionBound (nodes.map BlockNode.order)
  have cubeBound:(nodes.map (fun node=>node.order^3)).sum≤n^3:=by
    simpa only [List.map_map,Function.comp_def,total] using cubes
  have mapped:=parent_sweep_sum_bound p nodes positive
  have sumBound:=mapped.trans (Nat.mul_le_mul_left _ cubeBound)
  have square:8*n*n+24*n+64+7≤103*n^3:=by
    nlinarith only [powers.1,powers.2.1,powers.2.2.1]
  have cubic:=Nat.mul_le_mul_left 512 powers.2.2.2.2
  dsimp [sourceLevelWork,sourceRepeatLevelBudget]
  norm_num at sumBound ⊢
  calc
    _≤1048576*(p.newtonCount+p.wordWidth+p.seriesCount+3)*n^3+4199*n^3:=by
      nlinarith only [sumBound,square,cubic]
    _=(1048576*(p.newtonCount+p.wordWidth+p.seriesCount+3)+4199)*n^3:=by ring
    _≤(2097152*(p.newtonCount+p.wordWidth+p.seriesCount+3))*n^3:=by
      apply Nat.mul_le_mul_right
      omega
    _=_:=by ring

end SchurFormal.BFSLevelVM
