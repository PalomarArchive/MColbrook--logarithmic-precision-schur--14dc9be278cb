module
public import Schur.MainWorkPadding
public import Schur.BFSAllPathsLevel
public import Schur.RequestedSubdivisionControls
public section
namespace SchurFormal.MainVM
open SubdivisionValue BFSLevelVM ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem all_paths_level_budget_padding (p:Controls) (n:ℕ):
    allPathsLevelBudget p n+20≤(n+1)^3*2^50*(p.newtonCount+p.seriesCount+p.wordWidth+1):=by
  have h1:1≤(n+1)^3:=Nat.one_le_pow _ _ (by omega)
  have h2:n^2≤(n+1)^3:=(Nat.pow_le_pow_left (Nat.le_succ n) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have h3:n^3≤(n+1)^3:=Nat.pow_le_pow_left (Nat.le_succ n) 3
  have coeff:(p.newtonCount+2)*262144+4096*(p.wordWidth+p.seriesCount+2)+1044≤
      2^50*(p.newtonCount+p.seriesCount+p.wordWidth+1):=by omega
  calc
    allPathsLevelBudget p n+20≤
        (n+1)^3*((p.newtonCount+2)*262144+4096*(p.wordWidth+p.seriesCount+2)+1044):=by
      unfold allPathsLevelBudget
      have a:=Nat.mul_le_mul_left ((p.newtonCount+2)*262144) h3
      have b:=Nat.mul_le_mul_right (4096*(p.wordWidth+p.seriesCount+2)) h2
      have c:=Nat.mul_le_mul_left 20 h1
      nlinarith
    _≤(n+1)^3*(2^50*(p.newtonCount+p.seriesCount+p.wordWidth+1)):=Nat.mul_le_mul_left _ coeff
    _=(n+1)^3*2^50*(p.newtonCount+p.seriesCount+p.wordWidth+1):=by ring

theorem main_all_paths_total_work_padding (n kd kp:ℕ):
    let p:=requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)
    mainInitialisationCost n kd kp+33+
      ((requestParameters n kd kp).D*(allPathsLevelBudget p n+7)+8)+(48*n^2+50)≤mainWorkCap n kd kp:=by
  dsimp only
  let req:=requestParameters n kd kp
  let p:=requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)
  have level:=all_paths_level_budget_padding p n
  have iterations:p.newtonCount+p.seriesCount+p.wordWidth+1≤mainIterationCost n kd kp:=by
    dsimp only [p,requestedSubdivisionControls,mainIterationCost,req]
    omega
  have unit:1≤(n+1)^3:=Nat.one_le_pow _ _ (by omega)
  have iterPositive:1≤mainIterationCost n kd kp:=by unfold mainIterationCost;omega
  have localBound:allPathsLevelBudget p n+20≤(n+1)^3*2^50*mainIterationCost n kd kp:=
    level.trans (Nat.mul_le_mul_left _ iterations)
  have repeatBound:req.D*(allPathsLevelBudget p n+7)+8≤
      (n+1)^3*(2^60*(req.D+1)*mainIterationCost n kd kp):=by
    have charged:=Nat.mul_le_mul_left req.D localBound
    have reserve:8≤(n+1)^3*2^50*mainIterationCost n kd kp:=by nlinarith
    have factor:req.D*((n+1)^3*2^50*mainIterationCost n kd kp)+
        (n+1)^3*2^50*mainIterationCost n kd kp=
        (n+1)^3*(2^50*(req.D+1)*mainIterationCost n kd kp):=by ring
    calc
      _≤req.D*((n+1)^3*2^50*mainIterationCost n kd kp)+
          (n+1)^3*2^50*mainIterationCost n kd kp:=
        Nat.add_le_add ((Nat.mul_le_mul_left req.D (show allPathsLevelBudget p n+7≤allPathsLevelBudget p n+20 by omega)).trans charged) reserve
      _=(n+1)^3*(2^50*(req.D+1)*mainIterationCost n kd kp):=factor
      _≤(n+1)^3*(2^60*(req.D+1)*mainIterationCost n kd kp):=by gcongr <;> norm_num
  have outer:=main_outer_work_padding n kd kp
  unfold mainWorkCap
  nlinarith

end SchurFormal.MainVM
