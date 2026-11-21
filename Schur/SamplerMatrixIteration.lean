module
public import Schur.SamplerMatrixReady
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational SchurFormal.RandomWordVM
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def packetEntry {cap:ℕ} (tape:FairBitTape cap)
    (start b width J ell i:ℕ) : Option ℂ :=
  let offset:=start+2*width*i
  samplerWordEntry b J ell width (readWord tape offset width) (readWord tape (offset+width) width)

@[expose] noncomputable def outputEntry (s:MachineState matrixProgram) (base i:ℕ) : ℂ :=
  ⟨realValue (s.memory (base+2*i)),realValue (s.memory (base+2*i+1))⟩

theorem matrix_iteration_return {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap i:ℕ)
    (h:MatrixReady s start b width J ell count base used entryCap i)
    (hi:i<count) (hell1:1 ≤ ell) (hem:ell ≤ width) (hb:2 ≤ b)
    (hwb:width ≤ b) (hJpos:1 ≤ J)
    (hcap:start+2*width*count ≤ cap)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60) :
    ∃steps,steps ≤ 512*(width+J+1) ∧
      (runFrom matrixProgram A tape s steps).usedBits=start+2*width*(i+1) ∧
      (runFrom matrixProgram A tape s steps).reals 13=s.reals 13 ∧
      (runFrom matrixProgram A tape s steps).reals 22=s.reals 22 ∧
      ((MatrixReady (runFrom matrixProgram A tape s steps)
          start b width J ell count base used entryCap (i+1) ∧
        packetEntry tape start b width J ell i=
          some (outputEntry (runFrom matrixProgram A tape s steps) base i) ∧
        (∀address,address≠base+2*i → address≠base+2*i+1 →
          (runFrom matrixProgram A tape s steps).memory address=s.memory address)) ∨
       ((runFrom matrixProgram A tape s steps).pc=449 ∧
        (runFrom matrixProgram A tape s steps).status=.running ∧
        (runFrom matrixProgram A tape s steps).precision=some b ∧
        (runFrom matrixProgram A tape s steps).naturals 15=1 ∧
        (runFrom matrixProgram A tape s steps).naturals 8=used ∧
        packetEntry tape start b width J ell i=none ∧
        (runFrom matrixProgram A tape s steps).memory=s.memory)) := by
  let u:=prepared s
  have hprep:=prepare_steps A tape s h.pc h.status (by rw [h.index,h.size];exact hi) h.zero
  have hfit:start+2*width*i+2*width ≤ cap := by
    have hm:=Nat.mul_le_mul_left (2*width) (show i+1 ≤ count by omega)
    nlinarith
  obtain ⟨steps,hsteps,hpc,hs,hp,hmem,hbits,hvalue,h2,hpi,hn,ha⟩:=
    matrix_entry_call A tape u (start+2*width*i) width ell b J
      hell1 hem hb hwb hJpos rfl h.status h.precision
      (by simp [u,prepared,h.sampleWidth]) (by simp [u,prepared,h.cutoff])
      (by simp [u,prepared,h.terms]) h.bits hfit h.logTwo h.pi hscaled
  let t:=runFrom matrixProgram A tape u steps
  change t.usedBits=start+2*width*i+2*width at hbits
  change t.memory=s.memory at hmem
  change matrixEntryResult t=packetEntry tape start b width J ell i at hvalue
  change t.reals 13=s.reals 13 at h2
  change t.reals 22=s.reals 22 at hpi
  have houter:∀r:Fin 64,r.val<32 → t.naturals r=s.naturals r := by
    intro r hr
    exact (hn r hr).trans (matrix_prepared_natural s r hr)
  have hz:t.naturals 10=0 := (houter 10 (by decide)).trans h.zero
  have hn8:t.naturals 8=used := (houter 8 (by decide)).trans h.oldUsed
  by_cases hflag:t.naturals 55=0
  · have hbase:t.naturals 7=base := (houter 7 (by decide)).trans h.destination
    have hindex:t.naturals 13=i := (houter 13 (by decide)).trans h.index
    have hone:t.naturals 11=1 := (houter 11 (by decide)).trans h.one
    have htwo:t.naturals 12=2 := (houter 12 (by decide)).trans h.two
    have hstored:=entry_stored_steps A tape t base i hpc hs hz hflag hbase hindex hone htwo
    have hready:=matrix_stored_ready s t start b width J ell count base used entryCap i
      h hs hp hbits h2 hpi houter
    refine ⟨4+(steps+8),by nlinarith,?_⟩
    rw [runFrom_add,hprep,runFrom_add,hstored]
    refine ⟨by change t.usedBits=_;rw [hbits];ring,h2,hpi,Or.inl ⟨hready,?_,?_⟩⟩
    · have hv:packetEntry tape start b width J ell i=
          some ⟨realValue (t.reals 26),realValue (t.reals 27)⟩ := by
        simpa [matrixEntryResult,hflag] using hvalue.symm
      simpa [outputEntry,stored,Function.update_apply] using hv
    · intro address hne hne1
      simpa [stored,Function.update_apply,hne,hne1] using congrFun hmem address
  · have hrejected:=entry_rejected_steps A tape t hpc hs hz hflag
    refine ⟨4+(steps+3),by nlinarith,?_⟩
    rw [runFrom_add,hprep,runFrom_add,hrejected]
    refine ⟨by change t.usedBits=_;rw [hbits];ring,h2,hpi,Or.inr ?_⟩
    refine ⟨rfl,hs,hp,by simp [rejected],?_,?_,hmem⟩
    · simpa [rejected] using hn8
    · simpa [matrixEntryResult,hflag] using hvalue.symm

#print axioms matrix_iteration_return
end SchurFormal.SamplerMatrixVM
