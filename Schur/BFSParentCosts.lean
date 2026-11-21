module
public import Schur.SubdivisionEntryBudget
public import Schur.BFSSweepNumerics
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem sum_parent_squares (orders : List ℕ) :
    (orders.map (fun m=>m^2)).sum≤orders.sum^2 := by
  induction orders with
  | nil => simp
  | cons m orders ih =>
    simp only [List.map_cons,List.sum_cons] at *
    calc
      m^2+(orders.map (fun m=>m^2)).sum≤m^2+orders.sum^2:=Nat.add_le_add_left ih _
      _≤(m+orders.sum)^2:=by nlinarith only [Nat.zero_le (m*orders.sum)]

theorem sum_parent_cubes (orders : List ℕ) :
    (orders.map (fun m=>m^3)).sum≤orders.sum^3 := by
  induction orders with
  | nil => simp
  | cons m orders ih =>
    simp only [List.map_cons,List.sum_cons] at *
    calc
      m^3+(orders.map (fun m=>m^3)).sum≤m^3+orders.sum^3:=Nat.add_le_add_left ih _
      _≤(m+orders.sum)^3:=by
        nlinarith only [Nat.zero_le (m*m*orders.sum),Nat.zero_le (m*orders.sum*orders.sum)]

theorem sum_shifted_parent_squares (orders : List ℕ) (positive : ∀m∈orders,0<m) :
    (orders.map (fun m=>(m+1)^2)).sum≤4*orders.sum^2 := by
  have pointwise : (orders.map (fun m=>(m+1)^2)).sum≤4*(orders.map (fun m=>m^2)).sum := by
    induction orders with
    | nil=>simp
    | cons m orders ih=>
      have hm:=positive m (by simp)
      have rest:=ih (fun x hx=>positive x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons]
      have point: (m+1)^2≤4*m^2:=by nlinarith
      nlinarith
  exact pointwise.trans (Nat.mul_le_mul_left 4 (sum_parent_squares orders))

theorem sum_shifted_parent_cubes (orders : List ℕ) (positive : ∀m∈orders,0<m) :
    (orders.map (fun m=>(m+1)^3)).sum≤8*orders.sum^3 := by
  have pointwise : (orders.map (fun m=>(m+1)^3)).sum≤8*(orders.map (fun m=>m^3)).sum := by
    induction orders with
    | nil=>simp
    | cons m orders ih=>
      have hm:=positive m (by simp)
      have rest:=ih (fun x hx=>positive x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons]
      have point: (m+1)^3≤8*m^3 := by
        have hpow:=Nat.pow_le_pow_left (show m+1≤2*m by omega) 3
        simpa only [Nat.mul_pow,show (2:ℕ)^3=8 by decide] using hpow
      nlinarith
  exact pointwise.trans (Nat.mul_le_mul_left 8 (sum_parent_cubes orders))

@[expose] def allPathParentBudget (p : Controls) (m : ℕ) : ℕ :=
  (p.newtonCount+2)*32768*(m+1)^3+
    1024*(m+1)^2*(p.wordWidth+p.seriesCount+1)+1024*(m+1)^2

theorem sum_allPathParentBudget (p : Controls) (nodes : List BlockNode) (n : ℕ)
    (positive : PositiveNodes nodes) (total : (nodes.map BlockNode.order).sum=n) :
    (nodes.map (fun node=>allPathParentBudget p node.order)).sum≤
      (p.newtonCount+2)*262144*n^3+4096*n^2*(p.wordWidth+p.seriesCount+2) := by
  have hp : ∀m∈nodes.map BlockNode.order,0<m := by
    intro m hm
    obtain ⟨node,hn,rfl⟩:=List.mem_map.mp hm
    exact positive node hn
  have squares:=sum_shifted_parent_squares (nodes.map BlockNode.order) hp
  have cubes:=sum_shifted_parent_cubes (nodes.map BlockNode.order) hp
  rw [total] at squares cubes
  have expansion : (nodes.map (fun node=>allPathParentBudget p node.order)).sum=
      (p.newtonCount+2)*32768*((nodes.map BlockNode.order).map (fun m=>(m+1)^3)).sum+
      1024*((nodes.map BlockNode.order).map (fun m=>(m+1)^2)).sum*(p.wordWidth+p.seriesCount+2) := by
    clear positive total hp squares cubes
    induction nodes with
    | nil=>simp
    | cons node nodes ih=>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      unfold allPathParentBudget
      ring
  rw [expansion]
  nlinarith only [Nat.mul_le_mul_left ((p.newtonCount+2)*32768) cubes,
    Nat.mul_le_mul_right (p.wordWidth+p.seriesCount+2) (Nat.mul_le_mul_left 1024 squares)]

#print axioms sum_parent_squares
#print axioms sum_parent_cubes
#print axioms sum_shifted_parent_squares
#print axioms sum_shifted_parent_cubes
#print axioms sum_allPathParentBudget
end SchurFormal.BFSLevelVM
