import LengthGrowth.ActualFlow.MaterialForceInterpolation
import LengthGrowth.ActualFlow.SmoothForceMass

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.ForwardImmersion

private theorem slice_speed_budget {g d y l K : ℝ} (dp : 0<d) (yp : 0≤y) (lp : 0<l)
    (per : 1≤d*l^5) (osc : g^2≤d/l+2*K) (k4 : K^4≤d^3*y) :
    |g|≤(2+d^(1/60:ℝ))*(d+d^(-(2/3):ℝ)*y)^(7/12:ℝ) := by
  let w := d^(-(2/3):ℝ)*y
  let B := d+w
  let X := d^(1/60:ℝ)
  let b := B^(7/12:ℝ)
  have wp : 0≤w := mul_nonneg (Real.rpow_nonneg dp.le _) yp
  have bp : 0<B := add_pos_of_pos_of_nonneg dp wp
  have db : d≤B := le_add_of_nonneg_right wp
  have wb : w≤B := le_add_of_nonneg_left dp.le
  have xp : 0≤X := Real.rpow_nonneg dp.le _
  have sp : 0≤b := Real.rpow_nonneg bp.le _
  have len : 1≤d^(1/5:ℝ)*l := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (mul_nonneg (Real.rpow_nonneg dp.le _) lp.le)
    rw [one_pow,mul_pow,←Real.rpow_natCast (d^(1/5:ℝ)) 5,←Real.rpow_mul dp.le]
    norm_num
    exact per
  have mean : d/l ≤ X^2*b^2 := by
    have gain := mul_le_mul_of_nonneg_left len dp.le
    have m : d/l≤d*d^(1/5:ℝ) := (div_le_iff₀ lp).mpr (by linarith only [gain])
    have identity : d*d^(1/5:ℝ) = X^2*d^(7/6:ℝ) := by
      dsimp [X]
      rw [←Real.rpow_natCast (d^(1/60:ℝ)) 2,←Real.rpow_mul dp.le,←Real.rpow_add dp]
      conv_lhs => lhs; rw [← Real.rpow_one d]
      rw [←Real.rpow_add dp]
      norm_num
    rw [identity] at m
    apply m.trans (mul_le_mul_of_nonneg_left _ (sq_nonneg X))
    dsimp only [b]
    rw [←Real.rpow_natCast (B^(7/12:ℝ)) 2,←Real.rpow_mul bp.le]
    rw [show (7/12:ℝ)*↑(2:ℕ)=7/6 by norm_num]
    exact Real.rpow_le_rpow dp.le db (by norm_num)
  have corr : K ≤ b^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (sq_nonneg b)
    have dw : d^3*y=d^(11/3:ℝ)*w := by
      dsimp only [w]
      rw [←mul_assoc,←Real.rpow_add dp]
      norm_num
    have compare := mul_le_mul (Real.rpow_le_rpow dp.le db (by norm_num : (0:ℝ)≤11/3)) wb
      wp (Real.rpow_nonneg bp.le _)
    rw [dw] at k4
    apply (k4.trans compare).trans_eq
    dsimp only [b]
    rw [←pow_mul,←Real.rpow_natCast (B^(7/12:ℝ)) (2*4),←Real.rpow_mul bp.le]
    conv_lhs => rhs; rw [←Real.rpow_one B]
    rw [←Real.rpow_add bp]
    norm_num
  change |g|≤(2+X)*b
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg (by linarith) sp)
  rw [sq_abs,mul_pow]
  have mult := mul_le_mul_of_nonneg_right (show X^2+2≤(2+X)^2 by nlinarith only [xp]) (sq_nonneg b)
  nlinarith only [osc,mean,corr,mult]

variable (c : ForwardImmersion)

/-- A single speed majorant, evaluated solely from the two geometric slice integrals. -/
def materialSpeedEnvelope (t : ℝ) : ℝ :=
  (2+(c.dissipation t)^(1/60:ℝ))*
    (c.dissipation t+(c.dissipation t)^(-(2/3):ℝ)*c.forceSecondMass t)^(7/12:ℝ)

theorem materialSpeedEnvelope_pos {t : ℝ} (ht : 0≤t) : 0<c.materialSpeedEnvelope t := by
  have dp := c.force_dissipation_pos ht
  have wp := mul_nonneg (Real.rpow_nonneg dp.le (-(2/3):ℝ)) (c.forceSecondMass_nonneg t)
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg dp wp) _)

theorem material_force_le_speedEnvelope {t : ℝ} (ht : 0≤t) (u : ℝ) :
    |force (c.position t) u|≤c.materialSpeedEnvelope t := by
  let p := c.regularPositionAt ht
  have per := p.closedFrenetCurve.one_le_dissipation_period_fifth
  rw [p.closedFrenetCurve_dissipation,p.closedFrenetCurve_period] at per
  obtain ⟨K,_,osc,k4⟩ := c.material_force_slice_interpolation ht u
  exact slice_speed_budget (c.force_dissipation_pos ht) (c.forceSecondMass_nonneg t)
    (c.length_pos ht) per osc k4

theorem materialSpeedEnvelope_smooth : ContDiffOn ℝ ∞ c.materialSpeedEnvelope (Ioi 0) := by
  have d := c.dissipation_smooth_positive
  have dne (t:ℝ) (ht:t∈Ioi (0:ℝ)) := (c.force_dissipation_pos ht.le).ne'
  have w := (d.rpow_const_of_ne (p:=(-(2/3):ℝ)) dne).mul c.forceSecondMass_smooth_positive
  apply (contDiffOn_const.add (d.rpow_const_of_ne dne)).mul
  apply (d.add w).rpow_const_of_ne
  intro t ht
  exact (add_pos_of_pos_of_nonneg (c.force_dissipation_pos ht.le)
    (mul_nonneg (Real.rpow_nonneg (c.dissipation_nonneg t) _) (c.forceSecondMass_nonneg t))).ne'

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.material_force_le_speedEnvelope
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.materialSpeedEnvelope_smooth
