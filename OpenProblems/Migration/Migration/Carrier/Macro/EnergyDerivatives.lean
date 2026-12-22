import Migration.Carrier.Macro.PointBalance

/-! # Differentiate the flux and the indefinite quadratic form -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {f g h : ℝ → ℂ} {b r : ℝ → ℝ} {t d k s L : ℝ} {u v w : ℂ}

theorem dot_eq (x y : ℂ) : dot x y = inner ℝ x y := by
  rw [real_inner_eq_re_inner ℂ]
  change dot x y = (y * conj x).re
  simp only [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem dot_d (a : HasDerivAt f u t) (b : HasDerivAt g v t) :
    HasDerivAt (fun x => dot (f x) (g x)) (dot u (g t) + dot (f t) v) t := by
  simp only [dot_eq]
  rw [add_comm]
  exact a.inner ℝ b

theorem flux_d (a : HasDerivAt f u t) (b : HasDerivAt g v t) (c : HasDerivAt h w t)
    (s r L : ℝ) :
    HasDerivAt (fun x => flux s r L (f x) (g x) (h x))
      (2*s*(dot v (h t)+dot (g t) w+r*(dot v (f t)+dot (g t) u)) +
        L*(dot u (g t)+dot (f t) v)) t :=
  (((dot_d b c).add ((dot_d b a).const_mul r)).const_mul (2*s)).add
    ((dot_d a b).const_mul L)

theorem energy_d (a : HasDerivAt f u t) (p : HasDerivAt g v t)
    (e : HasDerivAt r (k*r t) t) (c : HasDerivAt b d t) (s : ℝ) :
    HasDerivAt (fun x => energy s (r x) (b x) (f x) (g x))
      (change s (r t) k (b t) d (f t) (g t) u v) t := by
  unfold change
  rw [dot_eq,dot_eq,add_assoc]
  exact (p.norm_sq.const_mul (-s)).add ((e.mul c).mul a.norm_sq)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.dot_eq
#print axioms MigrationGeometry.Carrier.Macro.flux_d
#print axioms MigrationGeometry.Carrier.Macro.energy_d
