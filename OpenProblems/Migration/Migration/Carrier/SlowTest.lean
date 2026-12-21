import Migration.Carrier.LiftedMean

/-! # Take variations of the actual slow position and its jets -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y U : ℝ → ℝ → ℂ} {e s t a x τ : ℝ}

def path (z w : ℂ) (s : ℝ) := z + (s:ℂ)*w

theorem path_zero (z w : ℂ) : path z w 0 = z := by simp [path]

theorem path_d (z w : ℂ) (s : ℝ) : HasDerivAt (path z w) w s := by
  apply (((hasDerivAt_id' s).ofReal_comp.mul_const w).const_add z).congr_deriv
  simp

def vary (Y U : ℝ → ℝ → ℂ) (e s t a : ℝ) :=
  path (Y t a) (((e/drift:ℝ):ℂ)*U t a) s

theorem vary_zero (Y U : ℝ → ℝ → ℂ) (e : ℝ) : vary Y U e 0 = Y := by
  funext t a
  exact path_zero _ _

theorem vary_a (d : ContDiff ℝ ∞ (Y t)) (f : ContDiff ℝ ∞ (U t)) (e s : ℝ) :
    da (vary Y U e s) t = vary (da Y) (da U) e s t := by
  funext a
  exact ((fast d a).add (((fast f a).const_mul ((e/drift:ℝ):ℂ)).const_mul (s:ℂ))).deriv

theorem vary_aa (d : ContDiff ℝ ∞ (Y t)) (f : ContDiff ℝ ∞ (U t)) (e s : ℝ) :
    da (da (vary Y U e s)) t = vary (da (da Y)) (da (da U)) e s t := by
  rw [show da (da (vary Y U e s)) t = deriv (da (vary Y U e s) t) from rfl,vary_a d f]
  exact vary_a (Y := da Y) (U := da U) (smooth_deriv d) (smooth_deriv f) e s

theorem vary_t (d : ContDiffAt ℝ ∞ (Function.uncurry Y) (t,a))
    (f : ContDiffAt ℝ ∞ (Function.uncurry U) (t,a)) (e s : ℝ) :
    dt (vary Y U e s) t a = vary (dt Y) (dt U) e s t a :=
  ((time_slice d).add (((time_slice f).const_mul ((e/drift:ℝ):ℂ)).const_mul (s:ℂ))).deriv

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.path_d
#print axioms MigrationGeometry.Carrier.Modulation.vary_a
#print axioms MigrationGeometry.Carrier.Modulation.vary_aa
#print axioms MigrationGeometry.Carrier.Modulation.vary_t
