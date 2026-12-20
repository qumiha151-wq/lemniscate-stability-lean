import SolitonClassification.Gap.UniformDrift

/-! # Constant modulus of the principal complex energy on both limiting components -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

def principal (r x y : ℝ) : ℂ := ((3*γ*r^2:ℝ):ℂ)+coord x y^2

theorem principal_zero (x y : ℝ) : principal 0 x y=coord x y^2 := by simp [principal]

theorem coord_norm (x y : ℝ) : ‖coord x y‖^2=x^2+y^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [coord,sq]

namespace Spot
variable {s : ℕ → Support} {t : ℕ → ℝ} {k : ℝ} (o : Spot s t)

def Z := principal o.R o.X o.Y

theorem norm (a : Aligned s k) : ‖o.Z‖=k^2 := by
  have h := o.balance a
  rcases mul_eq_zero.mp (o.split a.toRegime) with i|i
  · rw [Z,i,principal_zero,norm_pow,coord_norm]
    simpa [i] using h
  · have y : o.Y=0 := by rw [o.transverse a,i,mul_zero]
    have e : o.Z = ((k^2:ℝ):ℂ) := by
      rw [Z,principal,coord,y,←h,y]
      push_cast
      ring
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem principal_limit :
    Tendsto (fun n => principal ((s n).rad (t n)) ((s n).rX (t n)) ((s n).rY (t n)))
      atTop (𝓝 o.Z) := by
  have h : Continuous (fun z : ℝ × ℝ × ℝ => principal z.1 z.2.1 z.2.2) := by
    unfold principal coord
    fun_prop
  exact (h.tendsto _).comp (o.radius.prodMk_nhds (o.loadX.prodMk_nhds o.loadY))

end Spot

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.norm
#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.principal_limit
