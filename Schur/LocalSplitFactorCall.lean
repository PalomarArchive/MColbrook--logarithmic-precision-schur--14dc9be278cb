module
public import Schur.LocalSplitContext
public import Schur.QRFactorKernel
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.QRFactorVM SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_factor_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData)
    (X : Matrix (Fin p.m) (Fin p.m) ℂ) (hb : 2≤b) (hm : 1≤p.m)
    (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=4000) (hs : s.status=.running) (hp : s.precision=some b)
    (hn48 : s.naturals 48=p.m) (hn49 : s.naturals 49=rangeA p.work p.m)
    (hn50 : s.naturals 50=rangeR p.work p.m) (hn51 : s.naturals 51=rangeU p.work p.m)
    (hn52 : s.naturals 52=rangeScratch p.work p.m)
    (hX : factorMemoryMatrix p.m s.memory (rangeA p.work p.m)=X) (storage : StorageInvariant s) :
    ∃steps,steps≤4096*(p.m+1)^3 ∧
      let t := runFrom splitProgram A tape s steps
      SplitCallFrame s t ∧ t.pc=5500 ∧ t.naturals 63=0 ∧ StorageInvariant t ∧
        factorMemoryMatrix p.m t.memory (rangeR p.work p.m)=qrHouseholderR b X ∧
        factorMemoryMatrix p.m t.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2 ∧
        ∀a,(a<rangeR p.work p.m ∨ rangeR p.work p.m+2*p.m*p.m≤a)→
          (a<rangeU p.work p.m ∨ rangeU p.work p.m+2*p.m*p.m≤a)→
          FactorScratchOutside p.m (rangeScratch p.work p.m) a→t.memory a=s.memory a := by
  let e := factorEmbedding
  let src := projectState e.toRegisterEmbedding 0 s
  have srcX : factorMemoryMatrix p.m src.memory (rangeA p.work p.m)=X := hX
  have layout := range_layout p.work p.m
  obtain ⟨steps,hsteps,ret⟩ := factor_entry_return A tape src b p.m (rangeA p.work p.m)
    (rangeR p.work p.m) (rangeU p.work p.m) (rangeScratch p.work p.m)
    hb hm layout.2.2.1 layout.2.2.2.1 layout.2.2.2.2.1 hsmall rfl hs hp hn48 hn49 hn50 hn51 hn52
    (projectState_storageInvariant e.toRegisterEmbedding 0 s storage)
  have lowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [factor_embedding_reals];have h:i.val<32:=i.isLt;omega
  have lowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [factor_embedding_naturals];have h:i.val<64:=i.isLt;omega
  have f := split_call_frame e lowR lowN 1500 0 factor_code_1500 (fun _ h=>h) A tape s steps hpc
    ⟨ret.pc,ret.context.status,ret.context.precision.trans hp.symm,ret.bits⟩
  refine ⟨steps,hsteps,f.1,f.2.1,(f.2.2.2 63).trans ret.context.flag,
    runFrom_storageInvariant _ A tape s storage _,?_,?_,?_⟩
  · rw [f.2.2.1]
    simpa only [srcX] using ret.rMatrix
  · rw [f.2.2.1]
    simpa only [srcX] using ret.leftMatrix
  · intro a haR haU haS
    rw [f.2.2.1]
    exact ret.memory a haR haU haS

#print axioms split_factor_call
end SchurFormal.LocalSplitVM
