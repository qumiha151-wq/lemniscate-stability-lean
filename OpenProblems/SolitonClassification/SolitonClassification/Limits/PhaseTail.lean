import SolitonClassification.Limits.PhaseRemainder

/-! # A stress-dependent bound for the corrected phase speed -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def phasePrice (δ : ℝ) :=
  3*Profile.universal*Profile.universal/((√(2*δ))^3*δ)+1/(√(2*δ)*δ)

theorem Profile.tail_bound (p : Profile) {δ : ℝ} (d : 0<δ) {t : ℝ} (l : δ≤p.slow.w t) :
    |p.phaseTail t|≤phasePrice δ := by
  have i := d.trans_le l
  have j := p.slow.r_pos i
  have r : √(2*δ)≤p.slow.r t := by unfold Motion.r;gcongr
  have q : 0<Profile.universal := zero_lt_one.trans_le Profile.universal_large
  rw [Profile.phaseTail,phasePrice]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0<p.slow.r t^3*p.slow.w t),
    abs_of_pos (mul_pos j i),abs_of_pos p.ap,abs_mul,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<3)]
  have g := p.tangential_bound t
  have b := p.slow.v_bound i
  have m := p.sized.force t
  have u := p.a_le
  rw [←mul_one (3*Profile.universal)]
  gcongr

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.tail_bound
