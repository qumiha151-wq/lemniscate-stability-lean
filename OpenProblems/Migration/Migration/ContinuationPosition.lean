import Migration.ContinuationDriftLip
import Migration.ContinuationShape

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open GeometricRate

/-- Compare a scaled velocity or a scaled tangent. -/
theorem scale_diff {a b R d : ℝ} (ha : 0 < a) (lr : a ≤ R) (hd : |a-b| ≤ R*d)
    {x y : ℂ} {M N : ℝ} (hm : ‖x-y‖ ≤ M) (hn : ‖y‖ ≤ N) :
    ‖(a:ℂ)*x-(b:ℂ)*y‖ ≤ R*M + R*d*N := by
  rw [show (a:ℂ)*x-(b:ℂ)*y = (a:ℂ)*(x-y) + ((a-b:ℝ):ℂ)*y from by push_cast; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul lr hm (norm_nonneg _) (ha.le.trans lr))
    (mul_le_mul hd hn (norm_nonneg _) ((abs_nonneg _).trans hd))

variable {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}

theorem PhasePath.nativeX_space (p : PhasePath h θ) (b : ℂ) (r t x : ℝ) :
    HasDerivAt (nativeX b r θ t) (density (radiusFromPhase r θ) θ t x) x := by
  have c : Continuous (density (radiusFromPhase r θ) θ t) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (p.smooth t).continuous).mul continuous_const))
  exact ((c.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _)

def driftCost (R B e d : ℝ) := R*(49*B^3*e)+R*d*(17*B^3)

def rateOfMean (r : ℝ) (θ : ℝ → ℝ → ℝ) (t : ℝ) :=
  (radiusFromPhase r θ t:ℂ)*meanX (velocity (θ t))

theorem PhasePath.mean_shift (p : PhasePath h θ) (a : ℂ) {r : ℝ} (hr : 0<r)
    {t : ℝ} (ht : t∈Icc 0 h) : (∫ u in (0:ℝ)..t, rateOfMean r θ u) =
      meanX (nativeX a r θ t) - meanX (nativeX a r θ 0) := by
  have c : Continuous (rateOfMean r θ) := (Complex.continuous_ofReal.comp (p.r_cont r)).mul
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun u x => velocity (θ u) x) p.velocity_cont 0 period).div_const _)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (p.meanX_cont a r).continuousOn (fun u hu => p.meanX_rate a hr
      ⟨hu.1,hu.2.trans_le ht.2⟩) (c.intervalIntegrable ..)

theorem PhasePath.position_bound (p : PhasePath h θ) (q : PhasePath k ψ)
    {r s : ℝ} (hr : 0<r) (hs : 0<s) (a b : ℂ)
    {t R B e d : ℝ} (ht : t ∈ Icc 0 h) (ht' : t ∈ Icc 0 k) (hb : 1≤B) (he : 0≤e)
    (lr : ∀ u∈Icc 0 t, radiusFromPhase r θ u ≤ R)
    (hd : ∀ u∈Icc 0 t, |radiusFromPhase r θ u - radiusFromPhase s ψ u| ≤ R*d)
    (hf : ∀ u∈Icc 0 t, jetEn 1 (θ u)+jetEn 2 (θ u) ≤ B)
    (hg : ∀ u∈Icc 0 t, jetEn 1 (ψ u)+jetEn 2 (ψ u) ≤ B)
    (diff : ∀ u∈Icc 0 t, phaseEnergy (θ u-ψ u) ≤ e^2) (x : ℝ) (hx : x∈Icc 0 period) :
    ‖nativeX a r θ t x - nativeX b s ψ t x‖ ≤
      ‖meanX (nativeX a r θ 0) - meanX (nativeX b s ψ 0)‖ +
        t*driftCost R B e d + (R*(2*e)+R*d)*period := by
  have cur : t ∈ Icc 0 t := ⟨ht.1,le_rfl⟩
  have slope (y : ℝ) (_ : y ∈ Icc 0 period) :
      ‖density (radiusFromPhase r θ) θ t y - density (radiusFromPhase s ψ) ψ t y‖ ≤
        R*(2*e)+R*d := by
    have z := energy_point he (p.smooth t) (p.periodic t) (q.smooth t) (q.periodic t) (diff t cur) y
    simpa only [density,mul_one] using scale_diff (metric_positive hr θ t) (lr t cur) (hd t cur)
      ((dir_lip _ _).trans z.1) (dir_unit (ψ t y)).le
  apply (slope_to_position (p.nativeX_space a r t) (q.nativeX_space b s t) slope x hx).trans
  apply add_le_add_left
  have bound (u : ℝ) (hu : u ∈ Icc 0 t) :
      ‖rateOfMean r θ u - rateOfMean s ψ u‖ ≤ driftCost R B e d := by
    obtain ⟨w,z⟩ := mean_velocity_bounds hb he (p.smooth u) (p.periodic u)
      (q.smooth u) (q.periodic u) (hf u hu) (hg u hu) (diff u hu)
    exact scale_diff (metric_positive hr θ u) (lr u hu) (hd u hu) z w
  have c {m : ℝ} {φ : ℝ → ℝ → ℝ} (o : PhasePath m φ) (l : ℝ) :
      Continuous (rateOfMean l φ) := (Complex.continuous_ofReal.comp (o.r_cont l)).mul
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun u y => velocity (φ u) y) o.velocity_cont 0 period).div_const _)
  have i := (intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun u => rateOfMean r θ u-rateOfMean s ψ u) ht.1).trans
    (intervalIntegral.integral_mono_on (μ:=volume) ht.1
      (((c p r).sub (c q s)).norm.intervalIntegrable ..) intervalIntegrable_const bound)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_sub
    ((c p r).intervalIntegrable ..) ((c q s).intervalIntegrable ..),
    p.mean_shift a hr ht, q.mean_shift b hs ht'] at i
  rw [show ∀ x y z w : ℂ, x-y-(z-w) = x-z-(y-w) by intros; abel] at i
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm]; exact add_le_add le_rfl i)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.position_bound
