import SolitonClassification.Mirror.OvalMarks

/-! # Simultaneous limits of the three body measurements at a moving point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def measures (p : Profile) (x : ℝ) := (p.along x/√(p.slow.w x),markRatio p x,p.slow.w x)

theorem reading_period (p : Profile) : Function.Periodic (measures p) p.length := by
  intro x
  simp only [measures,markRatio,p.w_period p.lap x,p.along_period p.lap x,p.across_period p.lap x]

theorem reading_limit {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W) (e : Ellipse Y W)
    {σ : ℝ} (h : Ellipse.Signed Y W σ) {u : ℕ → ℝ} {s : ℝ} (l : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => measures (p n) (u n)) atTop
      (𝓝 (Selected.x (ratio Y) (Ellipse.polar Y W s),
        -(σ*Selected.y (ratio Y) (Ellipse.polar Y W s))/D,‖W s‖)) := by
  have f : Tendsto (fun n => (n,u n)) atTop (focus s) := tendsto_id.prodMk l
  have v := (a.norm s).comp f
  have t := (a.load_limit (e.live s)).comp f
  have r := radius_pos (e.live s)
  have b := ((Complex.continuous_re.tendsto _).comp t).div v.sqrt r.ne'
  have c := ((Complex.continuous_im.tendsto _).comp t).div v.sqrt r.ne'
  obtain ⟨j,k⟩ := Bearing.rotation e.ratio_bounds.1 h.1 r (Ellipse.polar Y W s)
  unfold radius at j k
  rw [e.quotient h,radius,j] at b
  rw [e.quotient h,radius,k] at c
  simp only [Function.comp_def,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,
    sub_zero,add_zero,zero_add] at b c
  exact b.prodMk_nhds ((c.neg.div_const D).prodMk_nhds v)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.reading_period
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.reading_limit
