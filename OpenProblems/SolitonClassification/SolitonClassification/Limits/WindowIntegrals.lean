import SolitonClassification.Limits.WindowCounts

/-! # Absolute turning and energy of every shorter physical interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem subintegral {s t u : ℝ} (i : s≤t) (j : t≤s+u) (x : ℝ)
    {f : ℝ → ℝ} (a : Function.Periodic f (p.A*u)) (c : Continuous f) (m : ∀ t, 0≤f t) :
    (∫ y in p.arcAt s..p.arcAt t, f y)≤∫ y in p.arcAt x..p.arcAt (x+u), f y := by
  rw [p.arc_shift,a.intervalIntegral_add_eq _ (p.arcAt s),←p.arc_shift]
  exact intervalIntegral.integral_mono_interval le_rfl (p.arcAt_strict.monotone i)
    (p.arcAt_strict.monotone j) (Eventually.of_forall m) (c.intervalIntegrable _ _)

theorem subabsolute {s t u : ℝ} (r : p.SupportLap u) (i : s≤t)
    (j : t≤s+u) (x : ℝ) : p.absolute s t≤p.absolute x (x+u) :=
  div_le_div_of_nonneg_right
    (p.subintegral i j x (r.k.comp abs) p.curvature_cont.abs (fun _ => abs_nonneg _)) p.Hp.le

theorem subenergy {s t u : ℝ} (r : p.SupportLap u) (i : s≤t) (j : t≤s+u) (x : ℝ) :
    p.arcBending s t/p.A^3≤p.arcBending x (x+u)/p.A^3 :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (p.subintegral i j x (r.k.comp (fun x => x^2)) (p.curvature_cont.pow _) (fun _ => sq_nonneg _))
    two_pos.le) (pow_nonneg p.Ap.le _)

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.subabsolute
#print axioms ClosedSimilarity.Limits.Profile.subenergy
