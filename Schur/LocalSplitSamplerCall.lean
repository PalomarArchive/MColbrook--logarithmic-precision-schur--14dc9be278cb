module
public import Schur.LocalSplitRandomFrame
public import Schur.SamplerMatrixRefinement
public import Schur.SamplerMatrixConditionalCap
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.SamplerMatrixVM
open SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_sampler_some_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hell1 : 1≤p.ell) (hem : p.ell≤p.width) (hb : 2≤b) (hwb : p.width≤b) (hJ : 1≤p.terms)
    (hpc : s.pc=3200) (hs : s.status=.running) (hp : s.precision=some b)
    (hn3 : s.naturals 3=p.width) (hn4 : s.naturals 4=p.terms) (hn5 : s.naturals 5=p.ell)
    (hn6 : s.naturals 6=p.m*r) (hn7 : s.naturals 7=sampleBase p.work p.m)
    (hn8 : s.naturals 8=used) (hn9 : s.naturals 9=p.cap)
    (h2 : realValue (s.reals 13)=samplerReducedLog b p.terms 2)
    (hpi : realValue (s.reals 22)=samplerRoundedPi b p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2≤1/(2:ℝ)^60)
    (O : Matrix (Fin p.m) (Fin r) ℂ) (nextBit nextEntry : ℕ)
    (hvalue : samplerMatrixAt tape s.usedBits used p.cap b p.terms p.ell p.width p.m r=
      some (O,nextBit,nextEntry)) (hcap : nextBit≤cap) :
    ∃steps,steps≤512*(p.m*r)*(p.width+p.terms+1)+10 ∧
      let t := runFrom splitProgram A tape s steps
      SplitRegisterFrame s t ∧ t.pc=3649 ∧ t.usedBits=nextBit ∧ t.naturals 15=0 ∧
        t.naturals 8=nextEntry ∧
        (∀i j,memoryComplex t.memory (sampleBase p.work p.m) r i.val j.val=O i j) ∧
        (∀a,a<sampleBase p.work p.m ∨ sampleBase p.work p.m+2*(p.m*r)≤a→t.memory a=s.memory a) := by
  let e := samplerEmbedding
  let src := projectState e.toRegisterEmbedding 0 s
  have lowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [sampler_embedding_reals];have h:i.val<32:=i.isLt;omega
  have lowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [sampler_embedding_naturals];have h:i.val<64:=i.isLt;omega
  obtain ⟨steps,hsteps,pc,status,precision,bits,flag,entries,values,outside,logTwo,pi⟩ :=
    sampler_matrix_some_return A tape src s.usedBits b p.width p.terms p.ell (sampleBase p.work p.m)
      used p.cap O nextBit nextEntry hvalue
      hell1 hem hb hwb hJ rfl hs hp hn3 hn4 hn5 hn6 hn7 hn8 hn9 rfl hcap h2 hpi hscaled
  have f := split_random_call_frame e lowR lowN 449 0 matrix_program_return (fun _ h=>h)
    A tape s steps hpc ⟨pc,status,precision.trans hp.symm⟩
  refine ⟨steps,hsteps,f.1,f.2.1,f.2.2.2.1.trans bits,?_,?_,?_,?_⟩
  · exact (f.2.2.2.2 15).trans flag
  · exact (f.2.2.2.2 8).trans entries
  · intro i j;rw [f.2.2.1];exact values i j
  · intro a ha;rw [f.2.2.1];exact outside a ha

theorem split_sampler_all_paths_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hell1 : 1≤p.ell) (hem : p.ell≤p.width) (hb : 2≤b) (hwb : p.width≤b) (hJ : 1≤p.terms)
    (hpc : s.pc=3200) (hs : s.status=.running) (hp : s.precision=some b)
    (hn3 : s.naturals 3=p.width) (hn4 : s.naturals 4=p.terms) (hn5 : s.naturals 5=p.ell)
    (hn6 : s.naturals 6=p.m*r) (hn7 : s.naturals 7=sampleBase p.work p.m)
    (hn8 : s.naturals 8=used) (hn9 : s.naturals 9=p.cap)
    (h2 : realValue (s.reals 13)=samplerReducedLog b p.terms 2)
    (hpi : realValue (s.reals 22)=samplerRoundedPi b p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hcap : used+p.m*r≤p.cap→s.usedBits+2*p.width*(p.m*r)≤cap) :
    ∃steps,steps≤512*(p.m*r)*(p.width+p.terms+1)+10 ∧
      let t := runFrom splitProgram A tape s steps
      SplitRegisterFrame s t ∧ t.pc=3649 ∧ t.usedBits≤s.usedBits+2*p.width*(p.m*r) ∧
        t.naturals 15≤1 ∧ t.naturals 8=(if t.naturals 15=0 then used+p.m*r else used) ∧
        (∀a,a<sampleBase p.work p.m ∨ sampleBase p.work p.m+2*(p.m*r)≤a→t.memory a=s.memory a) := by
  let e := samplerEmbedding
  let src := projectState e.toRegisterEmbedding 0 s
  have lowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [sampler_embedding_reals];have h:i.val<32:=i.isLt;omega
  have lowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [sampler_embedding_naturals];have h:i.val<64:=i.isLt;omega
  obtain ⟨steps,hsteps,pc,status,precision,bits,flag,entries,logTwo,pi,outside⟩ :=
    matrix_entry_total_conditional_cap A tape src s.usedBits b p.width p.terms p.ell (p.m*r)
      (sampleBase p.work p.m) used p.cap
      hell1 hem hb hwb hJ rfl hs hp hn3 hn4 hn5 hn6 hn7 hn8 hn9 rfl hcap h2 hpi hscaled
  have f := split_random_call_frame e lowR lowN 449 0 matrix_program_return (fun _ h=>h)
    A tape s steps hpc ⟨pc,status,precision.trans hp.symm⟩
  have h15 : (runFrom splitProgram A tape s steps).naturals 15=
      (runFrom matrixProgram A tape src steps).naturals 15 := f.2.2.2.2 15
  have h8 : (runFrom splitProgram A tape s steps).naturals 8=
      (runFrom matrixProgram A tape src steps).naturals 8 := f.2.2.2.2 8
  refine ⟨steps,hsteps,f.1,f.2.1,f.2.2.2.1.trans_le bits,h15.trans_le flag,?_,?_⟩
  · rw [h8,h15];exact entries
  · intro a ha;rw [f.2.2.1];exact outside a ha

#print axioms split_sampler_some_call
#print axioms split_sampler_all_paths_call
end SchurFormal.LocalSplitVM
