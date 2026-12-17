import LengthGrowth.Barrier.Tail
import LengthGrowth.Barrier.Barrier

/-! The explicit polynomials give a rotating profile. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open LengthGrowth.RotatingFront
open Tail Matching Short
open Real Terminal

namespace Data
set_option exponentiation.threshold 8192
set_option maxRecDepth 30000

theorem sound : Sound core colA colB radius := ⟨verified,radius_ends.1,radius_ends.2⟩

theorem core_freq : core.w = 78288977167272067214449396637350636170 := rfl

theorem core_launch : sample core 0 = origin seedP seedW := by
  obtain ⟨a,b,c,d⟩ := core_first
  rw [sample_start _ a b c d core_freq]
  norm_num [grid,seedP,seedW]

theorem core_land : sample core π = Y48 := by
  obtain ⟨a,b,c,d⟩ := core_last
  rw [sample_stop _ a b c d core_freq]
  norm_num [grid,Y48]

theorem colA_freq : colA.w = -912150740176627105263784252407808 := rfl

theorem colA_launch : sample colA 0 = origin (-33079 / 2^40) (-1473659 / 2^40) := by
  obtain ⟨a,b,c,d⟩ := colA_first
  rw [sample_start _ a b c d colA_freq]
  norm_num [grid]

theorem colA_land : sample colA π = W48Left := by
  obtain ⟨a,b,c,d⟩ := colA_last
  rw [sample_stop _ a b c d colA_freq]
  norm_num [grid,W48Left]

theorem colB_freq : colB.w = -112259497612496496778539832442880 := rfl

theorem colB_launch : sample colB 0 = origin (-1691909 / 2^40) (-181365 / 2^40) := by
  obtain ⟨a,b,c,d⟩ := colB_first
  rw [sample_start _ a b c d colB_freq]
  norm_num [grid]

theorem colB_land : sample colB π = W48Right := by
  obtain ⟨a,b,c,d⟩ := colB_last
  rw [sample_stop _ a b c d colB_freq]
  norm_num [grid,W48Right]

theorem fits : Fits core colA colB :=
  ⟨core_launch,colA_launch,colB_launch,core_land,colA_land,colB_land⟩

end Data

/-- Existence without a supplied initial condition, numerical oracle,
or assumption about an exact profile. -/
theorem exists_front : ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 :=
  Data.sound.front Data.fits

end

end LengthGrowth.Barrier
