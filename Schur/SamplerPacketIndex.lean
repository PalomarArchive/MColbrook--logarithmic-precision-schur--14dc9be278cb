module
public import Schur.GaussianCouplingPacket
public import Schur.SamplerMatrixValue
public section
namespace SchurFormal.SubdivisionValue
open Quantization RandomWordVM
set_option backward.isDefEq.respectTransparency false

theorem sampleGaussianArray_segment {cap : ℕ} (tape : FairBitTape cap)
    (start K b J ell width : ℕ) (k : Fin K) :
    sampleGaussianArray K b J ell width
      (segmentTape tape start (K*(width+width))) k=
      samplerWordEntry b J ell width
        (readWord tape (start+(width+width)*k.val) width)
        (readWord tape (start+(width+width)*k.val+width) width) := by
  have hfirst : (bitTapeSplit width width
      (bitTapeChunks K (width+width) (segmentTape tape start (K*(width+width))) k)).1=
      segmentTape tape (start+(width+width)*k.val) width := by
    funext i
    change tapeBit tape (start+(finProdFinEquiv (k,Fin.castAdd width i)).val)=
      tapeBit tape (start+(width+width)*k.val+i.val)
    congr 1
    change start+(i.val+(width+width)*k.val)=start+(width+width)*k.val+i.val
    omega
  have hsecond : (bitTapeSplit width width
      (bitTapeChunks K (width+width) (segmentTape tape start (K*(width+width))) k)).2=
      segmentTape tape (start+(width+width)*k.val+width) width := by
    funext i
    change tapeBit tape (start+(finProdFinEquiv (k,Fin.natAdd width i)).val)=
      tapeBit tape (start+(width+width)*k.val+width+i.val)
    congr 1
    change start+((width+i.val)+(width+width)*k.val)=start+(width+width)*k.val+width+i.val
    omega
  simp only [sampleGaussianArray,sampleGaussianPacket,hfirst,hsecond,segment_word]

theorem samplerMatrixEntries_eq_array {cap : ℕ} (tape : FairBitTape cap)
    (start b J ell width m r : ℕ) (i : Fin m) (j : Fin r) :
    samplerMatrixEntries tape start b J ell width m r i j=
      sampleGaussianArray (m*r) b J ell width
        (segmentTape tape start ((m*r)*(width+width))) (finProdFinEquiv (i,j)) := by
  rw [sampleGaussianArray_segment]
  have hoff : start+2*width*(i.val*r+j.val)=
      start+(width+width)*(finProdFinEquiv (i,j)).val := by
    change start+2*width*(i.val*r+j.val)=start+(width+width)*(j.val+r*i.val)
    ring
  dsimp only [samplerMatrixEntries]
  rw [hoff]

end SchurFormal.SubdivisionValue
