module
public import Schur.LocalSplitInitialization
public import Schur.LocalSplitNaturalResources
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_initialization_natural_reset {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (b:ℕ) (p:SplitData) (used M:ℕ)
    (hpc:s.pc=0) (h:SplitInputs s b p used) (res:SplitNaturalResources p M)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(runFrom splitProgram A tape s 35).naturals r≤M := by
  have arena:=res.heap
  dsimp [envelope] at arena
  have inputBound : p.input≤M:=by rw [←h.input];exact hNat 129
  have mBound : p.m≤M:=by rw [←h.order];exact hNat 128
  have axisBound : (if p.horizontal then 1 else 0)≤M:=by split_ifs <;>have hm:=res.two <;>omega
  let z:=p.m*p.m*2
  let updates : List (Fin 192×ℕ):=
    [(157,0),(158,1),(159,2),(133,0),(134,0),(145,p.m*p.m),(145,z),(144,p.work),
    (146,p.work+z),(147,p.work+z+z),(148,p.work+z+z+z),(161,4),(165,p.m*4),
    (149,p.work+z+z+z+z),(149,p.work+z+z+z+z+p.m*4),(151,p.work+z),
    (152,p.work+z+z),(153,p.work+z+z+z),(154,p.work+z+z+z+z),
    (155,p.work+z+z+z+z+z),(155,p.work+z+z+z+z+z+p.m*4),(162,10),
    (156,z*10),(156,z*10+p.work),(163,16),(165,p.m*16),(156,z*10+p.work+p.m*16),
    (164,20),(150,z*20),(150,z*20+p.work),(3,p.m),(4,if p.horizontal then 1 else 0),
    (5,p.input),(6,p.work)]
  have expression : (runFrom splitProgram A tape s 35).naturals =
      updates.foldl (fun f rv=>Function.update f rv.1 rv.2) s.naturals := by
    simp (maxSteps := 1000000) [runFrom,transition,hpc,h.status,h.precision,h.order,h.input,h.work,h.horizontal,
      naturalOperation,updates,z,List.foldl]
  have entryBound : ∀rv∈updates,rv.2≤M := by
    intro rv hrv
    simp only [updates,List.mem_cons,List.not_mem_nil,or_false] at hrv
    rcases hrv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals dsimp only [Prod.snd,z]
    all_goals first | exact inputBound | exact mBound | exact axisBound | nlinarith
  have foldBound : ∀(xs:List (Fin 192×ℕ)) (f:Fin 192→ℕ),
      (∀r,f r≤M)→(∀rv∈xs,rv.2≤M)→∀r,(xs.foldl (fun g rv=>Function.update g rv.1 rv.2) f) r≤M := by
    intro xs
    induction xs with
    | nil => intro f hf _ r;exact hf r
    | cons rv xs ih =>
      intro f hf hv
      apply ih
      · intro r
        simp only [Function.update_apply]
        split_ifs
        · exact hv rv (by simp)
        · exact hf r
      · intro x hx;exact hv x (by simp [hx])
  rw [expression]
  exact foldBound updates s.naturals hNat entryBound

theorem split_initialization_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (b:ℕ) (p:SplitData) (used M:ℕ)
    (hpc:s.pc=0) (h:SplitInputs s b p used) (res:SplitNaturalResources p M)
    (hNat:∀r,s.naturals r≤M) :
    (∀r,(runFrom splitProgram A tape s 35).naturals r≤M) ∧
    ∀u,u≤35→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^64) :=
  ⟨split_initialization_natural_reset A tape s b p used M hpc h res hNat,
    split_fixed_prefix A tape s M 35 res.literals hNat (by decide)⟩

#print axioms split_initialization_natural_reset
#print axioms split_initialization_natural_bounds
end SchurFormal.LocalSplitVM
