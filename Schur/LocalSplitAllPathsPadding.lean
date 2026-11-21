module
public import Schur.LocalSplitPaddingRanks
public import Schur.LocalSplitPaddingScan
public import Schur.LocalSplitScanCall
public import Schur.LocalSplitProjectorMemory
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem padding_stage_all_paths {n cap r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used nextEntry : ℕ)
    (h : SplitThresholdContext s b p used) (hr : r≤p.m)
    (hpc : s.pc=3649) (hflag : s.naturals 15=0)
    (hnext : s.naturals 8=nextEntry) (hRank : s.naturals 132=r)
    (P : Matrix (Fin p.m) (Fin p.m) ℂ) (O : Matrix (Fin p.m) (Fin r) ℂ)
    (hP : factorMemoryMatrix p.m s.memory p.work=P)
    (hO : ∀i j,memoryComplex s.memory (sampleBase p.work p.m) r i.val j.val=O i j)
    (storage : StorageInvariant s) :
    ∃steps≤64*(p.m+1)^2,
      let t:=runFrom splitProgram A tape s steps
      SplitThresholdContext t b p nextEntry ∧ t.pc=3782 ∧ t.naturals 9=(if matrixMagnitudeSafe p.R (qrPadToSquare hr O) then 0 else 1) ∧ t.naturals 132=r ∧
      factorMemoryMatrix p.m t.memory p.work=P ∧
      factorMemoryMatrix p.m t.memory (rangeO p.work p.m)=qrPadToSquare hr O ∧
      t.usedBits=s.usedBits ∧ StorageInvariant t ∧
      ∀a,(a<p.work ∨ envelope p.work p.m≤a)→t.memory a=s.memory a := by
  let v:=runFrom splitProgram A tape s 6
  obtain ⟨cv,vpc,vmem,vbits,v3,v4,v0⟩:=split_sample_commit A tape s b p used hpc h nextEntry hflag hnext
  have vr:=split_sample_commit_rank A tape s b p used r hpc h hflag hRank
  let cf:=4*(2*p.m*p.m)+3
  let f:=runFrom splitProgram A tape v cf
  obtain ⟨ff,fpc,fmem⟩:=pad_zero_call A tape v b (2*p.m*p.m) (rangeO p.work p.m) vpc cv.status cv.precision v3 v4
  have ctf:=split_threshold_context_call v f b p nextEntry cv ff
  have fr : f.naturals 132=r:=(ff.naturals 132 (by decide)).trans vr
  let d:=runFrom splitProgram A tape f 12
  obtain ⟨cd,dpc,dmem,dbits,dinputs⟩:=split_padding_prepare A tape f b p nextEntry fpc ctf r fr
  have dr:=split_padding_prepare_rank A tape f b p nextEntry r fpc ctf fr
  have dO : ∀i j,memoryComplex d.memory (sampleBase p.work p.m) r i.val j.val=O i j:=by
    intro i j
    have endBefore : rangeO p.work p.m+2*p.m*p.m≤sampleBase p.work p.m:=by dsimp [rangeO,sampleBase];nlinarith
    have same (a:ℕ) (ha:sampleBase p.work p.m≤a) : f.memory a=s.memory a:=by
      rw [fmem]
      rw [if_neg (by omega),vmem]
    rw [dmem]
    change Complex.mk (realValue (f.memory (address (sampleBase p.work p.m) r i.val j.val)))
      (realValue (f.memory (address (sampleBase p.work p.m) r i.val j.val+1)))=_
    rw [same _ (by dsimp [address];omega),same _ (by dsimp [address];omega)]
    exact hO i j
  have dzero : ∀i j:Fin p.m,r≤j.val→memoryComplex d.memory (rangeO p.work p.m) p.m i.val j.val=0:=by
    intro i j _
    have bounds:=address_bounds (base:=rangeO p.work p.m) i.isLt j.isLt
    rw [dmem]
    apply Complex.ext
    · change realValue (f.memory (address (rangeO p.work p.m) p.m i.val j.val))=0
      rw [fmem,if_pos (by omega)]
      exact v0
    · change realValue (f.memory (address (rangeO p.work p.m) p.m i.val j.val+1))=0
      rw [fmem,if_pos (by omega)]
      exact v0
  let cc:=(20*r+4)*p.m+5
  let c:=runFrom splitProgram A tape d cc
  obtain ⟨fc,cpc,cvalue,cout⟩:=split_padding_copy_call A tape d (sampleBase p.work p.m) (rangeO p.work p.m) hr O
    dpc cd.status dinputs (by dsimp [rangeO,sampleBase];nlinarith) dO dzero
  have ctc:=split_threshold_context_call d c b p nextEntry cd fc
  have crank : c.naturals 132=r:=(fc.naturals 132 (by decide)).trans dr
  let w:=runFrom splitProgram A tape c 5
  obtain ⟨cw,wpc,wmem,wbits,w3,w4,wlo,whi⟩:=split_padding_to_scan_sample A tape c b p nextEntry cpc ctc
  have wvalue : factorMemoryMatrix p.m w.memory (rangeO p.work p.m)=qrPadToSquare hr O:=by rw [wmem];exact cvalue
  obtain ⟨cs,hcs,fs,spc,sflag,smem⟩:=split_scan_call A tape w .sample (rangeO p.work p.m) p.R
    (qrPadToSquare hr O) wpc cw.status w3 w4 wlo whi wvalue
  let t:=runFrom splitProgram A tape w cs
  have ct:=split_threshold_context_call w t b p nextEntry cw fs
  have execution : runFrom splitProgram A tape s (6+(cf+(12+(cc+(5+cs)))))=t:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
  have prepRank : w.naturals 132=r:=split_padding_to_scan_rank A tape c b p nextEntry r cpc ctc crank
  refine ⟨6+(cf+(12+(cc+(5+cs)))),by dsimp [cf,cc];nlinarith [Nat.mul_le_mul_left p.m hr],?_⟩
  rw [execution]
  refine ⟨ct,spc,sflag,
    (fs.naturals 132 (by decide)).trans prepRank,?_,?_,
    fs.bits.trans (wbits.trans (fc.bits.trans (dbits.trans (ff.bits.trans vbits)))),?_,?_⟩
  · rw [smem,wmem]
    have beforeCopy : factorMemoryMatrix p.m c.memory p.work=factorMemoryMatrix p.m d.memory p.work:=projector_memory_matrix_before (m:=p.m) d.memory c.memory p.work (rangeO p.work p.m)
      (by dsimp [rangeO];omega) (fun a ha=>cout a (Or.inl ha))
    rw [beforeCopy,dmem]
    have beforeFill : factorMemoryMatrix p.m f.memory p.work=factorMemoryMatrix p.m v.memory p.work:=projector_memory_matrix_before (m:=p.m) v.memory f.memory p.work (rangeO p.work p.m)
      (by dsimp [rangeO];omega) (by intro a ha;rw [fmem,if_neg (by omega)])
    rw [beforeFill,vmem];exact hP
  · rw [smem,wmem];exact cvalue
  · have st:=runFrom_storageInvariant _ A tape s storage (6+(cf+(12+(cc+(5+cs)))))
    rwa [execution] at st
  · intro a ha
    have outside : a<rangeO p.work p.m ∨ rangeO p.work p.m+2*p.m*p.m≤a:=by
      rcases ha with ha|ha
      · left;dsimp [rangeO];omega
      · right;dsimp [rangeO,envelope] at *;nlinarith
    rw [congrFun smem a,congrFun wmem a,cout a outside,congrFun dmem a,fmem,if_neg (by omega),congrFun vmem a]


end SchurFormal.LocalSplitVM
