module
public import Schur.GridOffsetsKernel
public section
namespace SchurFormal.GridOffsetsVM
open Operational RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem grid_spacing_dyadic (H:ℕ) :
    (2:ℝ)^(3-(H:ℤ))=8*(2:ℝ)^(-(H:ℤ)):=by
  rw [sub_eq_add_neg,zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  norm_num

theorem grid_pair_of_segment {cap:ℕ} (tape:FairBitTape cap) (start m:ℕ) :
    gridPairOfBits m (segmentTape tape start (m+m))=
      (wordOfBits (segmentTape tape start m),wordOfBits (segmentTape tape (start+m) m)):=by
  apply Prod.ext
  · change wordOfBits ((bitTapeSplit m m (segmentTape tape start (m+m))).1)=_
    apply congrArg wordOfBits
    funext i
    rw [bitTapeSplit_fst]
    rfl
  · change wordOfBits ((bitTapeSplit m m (segmentTape tape start (m+m))).2)=_
    apply congrArg wordOfBits
    funext i
    rw [bitTapeSplit_snd]
    change tapeBit tape (start+(m+i.val))=tapeBit tape ((start+m)+i.val)
    congr 1
    omega

theorem grid_return_packet_values {cap:ℕ} (tape:FairBitTape cap)
    (s t:MachineState gridProgram) (start m b H:ℕ)
    (ret:GridOffsetsReturn tape s t start m b H) :
    let packet:=gridPairOfBits m (segmentTape tape start (m+m))
    realValue (t.reals 9)=8*(2:ℝ)^(-(H:ℤ))*((packet.1.val:ℝ)/(2:ℝ)^m) ∧
      realValue (t.reals 10)=8*(2:ℝ)^(-(H:ℤ))*((packet.2.val:ℝ)/(2:ℝ)^m):=by
  dsimp only
  rw [grid_pair_of_segment,segment_word,segment_word]
  exact ⟨by rw [ret.alpha,grid_spacing_dyadic],by rw [ret.beta,grid_spacing_dyadic]⟩

end SchurFormal.GridOffsetsVM
