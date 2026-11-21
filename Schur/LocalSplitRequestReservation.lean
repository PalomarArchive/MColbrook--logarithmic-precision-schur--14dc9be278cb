module
public import Schur.LocalSplitRequestPredecessor
public import Schur.LocalSplitRequestWindow
public import Schur.ExecutionComposition
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem runFrom_request_window_predecessor {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (start : s.pc=0) (steps : ℕ)
    (window : RequestWindow (runFrom splitProgram A tape s steps).pc)
    (running : (runFrom splitProgram A tape s steps).status=.running) :
    ∃j, steps=j+1 ∧
      (runFrom splitProgram A tape s j).pc.val=
        requestPredecessor (runFrom splitProgram A tape s steps).pc ∧
      (runFrom splitProgram A tape s j).status=.running := by
  cases steps with
  | zero => simp [runFrom,start,RequestWindow] at window
  | succ j =>
    refine ⟨j,rfl,?_,transition_running_prior A tape _ running⟩
    exact (transition_request_predecessor A tape _ window running).symm

/-- A raw descriptor visit necessarily passed the literal reserved-end guard.
This certificate holds for every tape before any packet success is assumed. -/
theorem split_descriptor_reservation {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (start : s.pc=0) (steps : ℕ)
    (descriptor : (runFrom splitProgram A tape s steps).pc=3219)
    (running : (runFrom splitProgram A tape s steps).status=.running) :
    let out:=runFrom splitProgram A tape s steps
    out.naturals 135+out.naturals 128*out.naturals 132 ≤ out.naturals 136 ∧
      out.naturals 132≠out.naturals 128 := by
  obtain ⟨j1,time1,value1,hs1⟩ :=
    runFrom_request_window_predecessor A tape s start steps
      (by rw [descriptor]; norm_num [RequestWindow]) running
  have pc1 : (runFrom splitProgram A tape s j1).pc=3206 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j1).pc.val=(3206:ℕ)
    simpa [descriptor,requestPredecessor] using value1
  obtain ⟨j2,time2,value2,hs2⟩ :=
    runFrom_request_window_predecessor A tape s start j1
      (by rw [pc1]; norm_num [RequestWindow]) hs1
  have pc2 : (runFrom splitProgram A tape s j2).pc=3205 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j2).pc.val=(3205:ℕ)
    simpa [pc1,requestPredecessor] using value2
  obtain ⟨j3,time3,value3,hs3⟩ :=
    runFrom_request_window_predecessor A tape s start j2
      (by rw [pc2]; norm_num [RequestWindow]) hs2
  have pc3 : (runFrom splitProgram A tape s j3).pc=3204 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j3).pc.val=(3204:ℕ)
    simpa [pc2,requestPredecessor] using value3
  obtain ⟨j4,time4,value4,hs4⟩ :=
    runFrom_request_window_predecessor A tape s start j3
      (by rw [pc3]; norm_num [RequestWindow]) hs3
  have pc4 : (runFrom splitProgram A tape s j4).pc=3203 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j4).pc.val=(3203:ℕ)
    simpa [pc3,requestPredecessor] using value4
  obtain ⟨j5,time5,value5,hs5⟩ :=
    runFrom_request_window_predecessor A tape s start j4
      (by rw [pc4]; norm_num [RequestWindow]) hs4
  have pc5 : (runFrom splitProgram A tape s j5).pc=3202 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j5).pc.val=(3202:ℕ)
    simpa [pc4,requestPredecessor] using value5
  obtain ⟨j6,time6,value6,hs6⟩ :=
    runFrom_request_window_predecessor A tape s start j5
      (by rw [pc5]; norm_num [RequestWindow]) hs5
  have pc6 : (runFrom splitProgram A tape s j6).pc=3201 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j6).pc.val=(3201:ℕ)
    simpa [pc5,requestPredecessor] using value6
  obtain ⟨j7,time7,value7,hs7⟩ :=
    runFrom_request_window_predecessor A tape s start j6
      (by rw [pc6]; norm_num [RequestWindow]) hs6
  have pc7 : (runFrom splitProgram A tape s j7).pc=3200 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j7).pc.val=(3200:ℕ)
    simpa [pc6,requestPredecessor] using value7
  obtain ⟨j8,time8,value8,hs8⟩ :=
    runFrom_request_window_predecessor A tape s start j7
      (by rw [pc7]; norm_num [RequestWindow]) hs7
  have pc8 : (runFrom splitProgram A tape s j8).pc=141 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j8).pc.val=(141:ℕ)
    simpa [pc7,requestPredecessor] using value8
  obtain ⟨j9,time9,value9,hs9⟩ :=
    runFrom_request_window_predecessor A tape s start j8
      (by rw [pc8]; norm_num [RequestWindow]) hs8
  have pc9 : (runFrom splitProgram A tape s j9).pc=140 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j9).pc.val=(140:ℕ)
    simpa [pc8,requestPredecessor] using value9
  obtain ⟨j10,time10,value10,hs10⟩ :=
    runFrom_request_window_predecessor A tape s start j9
      (by rw [pc9]; norm_num [RequestWindow]) hs9
  have pc10 : (runFrom splitProgram A tape s j10).pc=139 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j10).pc.val=(139:ℕ)
    simpa [pc9,requestPredecessor] using value10
  obtain ⟨j11,time11,value11,hs11⟩ :=
    runFrom_request_window_predecessor A tape s start j10
      (by rw [pc10]; norm_num [RequestWindow]) hs10
  have pc11 : (runFrom splitProgram A tape s j11).pc=138 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j11).pc.val=(138:ℕ)
    simpa [pc10,requestPredecessor] using value11
  obtain ⟨j12,time12,value12,hs12⟩ :=
    runFrom_request_window_predecessor A tape s start j11
      (by rw [pc11]; norm_num [RequestWindow]) hs11
  have pc12 : (runFrom splitProgram A tape s j12).pc=137 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j12).pc.val=(137:ℕ)
    simpa [pc11,requestPredecessor] using value12
  obtain ⟨j13,time13,value13,hs13⟩ :=
    runFrom_request_window_predecessor A tape s start j12
      (by rw [pc12]; norm_num [RequestWindow]) hs12
  have pc13 : (runFrom splitProgram A tape s j13).pc=136 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j13).pc.val=(136:ℕ)
    simpa [pc12,requestPredecessor] using value13
  obtain ⟨j14,time14,value14,hs14⟩ :=
    runFrom_request_window_predecessor A tape s start j13
      (by rw [pc13]; norm_num [RequestWindow]) hs13
  have pc14 : (runFrom splitProgram A tape s j14).pc=135 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j14).pc.val=(135:ℕ)
    simpa [pc13,requestPredecessor] using value14
  obtain ⟨j15,time15,value15,hs15⟩ :=
    runFrom_request_window_predecessor A tape s start j14
      (by rw [pc14]; norm_num [RequestWindow]) hs14
  have pc15 : (runFrom splitProgram A tape s j15).pc=134 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j15).pc.val=(134:ℕ)
    simpa [pc14,requestPredecessor] using value15
  obtain ⟨j16,time16,value16,hs16⟩ :=
    runFrom_request_window_predecessor A tape s start j15
      (by rw [pc15]; norm_num [RequestWindow]) hs15
  have pc16 : (runFrom splitProgram A tape s j16).pc=133 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j16).pc.val=(133:ℕ)
    simpa [pc15,requestPredecessor] using value16
  obtain ⟨j17,time17,value17,hs17⟩ :=
    runFrom_request_window_predecessor A tape s start j16
      (by rw [pc16]; norm_num [RequestWindow]) hs16
  have pc17 : (runFrom splitProgram A tape s j17).pc=132 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j17).pc.val=(132:ℕ)
    simpa [pc16,requestPredecessor] using value17
  obtain ⟨j18,time18,value18,hs18⟩ :=
    runFrom_request_window_predecessor A tape s start j17
      (by rw [pc17]; norm_num [RequestWindow]) hs17
  have pc18 : (runFrom splitProgram A tape s j18).pc=131 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j18).pc.val=(131:ℕ)
    simpa [pc17,requestPredecessor] using value18
  obtain ⟨j19,time19,value19,hs19⟩ :=
    runFrom_request_window_predecessor A tape s start j18
      (by rw [pc18]; norm_num [RequestWindow]) hs18
  have pc19 : (runFrom splitProgram A tape s j19).pc=130 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j19).pc.val=(130:ℕ)
    simpa [pc18,requestPredecessor] using value19
  obtain ⟨j20,time20,value20,hs20⟩ :=
    runFrom_request_window_predecessor A tape s start j19
      (by rw [pc19]; norm_num [RequestWindow]) hs19
  have pc20 : (runFrom splitProgram A tape s j20).pc=123 := by
    apply Fin.ext
    change (runFrom splitProgram A tape s j20).pc.val=(123:ℕ)
    simpa [pc19,requestPredecessor] using value20
  have time : steps=j20+20 := by omega
  let u:=runFrom splitProgram A tape s j20
  have execution : runFrom splitProgram A tape s steps=runFrom splitProgram A tape u 20 := by
    rw [time,runFrom_add]
  have atDescriptor : (runFrom splitProgram A tape u 20).pc=3219 := by
    rw [←execution]
    exact descriptor
  have result:=raw_request_window_nonfull A tape u pc20 hs20 atDescriptor
  dsimp only
  rw [execution]
  exact result

end SchurFormal.LocalSplitVM.RequestFlow
