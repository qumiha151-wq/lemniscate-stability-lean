import SolitonClassification.Sheets.ResolvingContact

/-! # A nonzero second-order opening resolves the exceptional leading pair -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Series

variable {s : Series} {θ : ℝ} {a b d e : ℕ → ℝ} {z : Frame}

theorem opening_gap (q : Opening θ z s.H (s.atFrame a d) (s.atFrame b e))
    (v : Tendsto (s.atFrame a d) atTop (𝓝 z)) :
    Tendsto (s.initialGap b e (s.axis a d) (s.anchor a d)) atTop
      (𝓝 (leadGap z (1/2):ℂ)) := by
  obtain ⟨_,_,w⟩ := q.gap
  have y := (s.high.inv_tendsto_atTop.smul ((s.align_limit v.snd_nhds).mul w)).neg
  rw [zero_smul,neg_zero] at y
  simp only [leadGap,sub_self,zero_mul,mul_zero,Complex.ofReal_zero]
  apply y.congr
  intro n
  simp only [initialGap,anchor,axis,Pi.inv_apply,H,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_pow]
  have u : ((s.p n).H:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (s.p n).Hp.ne'
  field_simp
  ring

theorem resolve_opposite (k : Zero θ) (v : s.Sampled d (θ+span)) (w : s.Sampled e θ)
    (i : 0<z.1.2) (j : coefficient θ z≠0)
    (h : Tendsto (s.atFrame a d) atTop (𝓝 z)) (y : Tendsto (s.atFrame b e) atTop (𝓝 z))
    (q : Opening θ z s.H (s.atFrame a d) (s.atFrame b e))
    {V : Frame} (p : Tendsto (fun n => s.H n^2 • (s.atFrame a d n-s.atFrame b e n))
      atTop (𝓝 V)) :
    s.Isolated θ a d b e 0 := by
  have r : s.Pairing θ a d b e z (1/2) :=
    ⟨⟨k.next,v,h,i,h.snd_nhds⟩,⟨k,w,y,i,h.snd_nhds⟩,opening_gap q h⟩
  exact r.exceptional (focused_of_second p) j q

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.opening_gap
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.resolve_opposite
