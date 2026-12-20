import SolitonClassification.Sheets.NearInflection

/-! # Compatibility of the physical normalization with the second order coefficient -/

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

theorem generator_limit (s : Series) : Tendsto (fun n => (s.p n).D) atTop (𝓝 1) := by
  have a : Tendsto (fun n => (s.p n).a-1) atTop (𝓝 0) := s.limit.fst_nhds
  have b : Tendsto (fun n => (s.p n).b) atTop (𝓝 0) := s.limit.snd_nhds
  simpa only [Profile.D,sub_add_cancel,zero_add,Complex.ofReal_one,
    Complex.ofReal_zero,zero_mul,add_zero] using!
    (a.add_const 1).ofReal.add (b.ofReal.mul_const Complex.I)

theorem align_limit (s : Series) {β : ℕ → ℝ} {t : ℝ} (u : Tendsto β atTop (𝓝 t)) :
    Tendsto (fun n => align (s.p n) (β n)) atTop (𝓝 (spin (-t))) := by
  simpa only [div_one] using!
    (((spin_c.tendsto _).comp u.neg).div s.generator_limit one_ne_zero)

variable {s : Series} {θ : ℝ} {a b d e β : ℕ → ℝ} {z : Frame}

theorem opening_zoom (q : Opening θ z s.H (s.atFrame a d) (s.atFrame b e))
    (v : Tendsto β atTop (𝓝 z.2)) :
    Tendsto (fun n => s.H n*((s.initialGap b e β (s.anchor a d) n).re))
      atTop (𝓝 (-coefficient θ z)) := by
  obtain ⟨w,i,r⟩ := q.gap
  rw [←i]
  have g := ((Complex.continuous_re.tendsto _).comp ((s.align_limit v).mul r)).neg
  apply g.congr
  intro n
  simp only [initialGap,anchor,Function.comp_apply,Complex.real_smul,Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  rw [mul_left_comm,←Complex.ofReal_pow,Complex.re_ofReal_mul,←neg_sub (draw _),mul_neg,
    Complex.neg_re]
  ring

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.generator_limit
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.align_limit
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.opening_zoom
