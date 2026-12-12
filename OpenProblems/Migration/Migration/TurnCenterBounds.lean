import Migration.DefectFourHull

noncomputable section
namespace MigrationGeometry.Flow.TurnCenter

theorem normalized_cap {x : ℝ} (e : 4*Real.pi^2*x^2 ≤ 12) : x ≤ 14/25 := by
  have lb : (157/50:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d2]
  have ps : (157/50:ℝ)^2 ≤ Real.pi^2 := pow_le_pow_left₀ (by norm_num) lb 2
  nlinarith only [e,mul_le_mul_of_nonneg_right ps (sq_nonneg x),sq_nonneg (x-14/25)]

/-- First harmonic cancellation from closure and the scalar Fourier tail. -/
theorem angle_bounds {x m q : ℝ} (x0 : 0≤x) (xc : x≤14/25)
    (m0 : 0≤m) (mx : m≤x) (first : 4*m^2 ≤ x^2+3*m^4/2)
    (q0 : 0≤q) (gradient : 4*x^2 ≤ q^2+3*m^4/2) :
    m≤13/25*x ∧ (99/50)*x≤q ∧ m^2+57/50*x≤13/10*x ∧ m^2+57/50*q≤61/50*q := by
  have m2:=pow_le_pow_left₀ m0 (mx.trans xc) 2
  have x2:=pow_le_pow_left₀ x0 xc 2
  have coarse : m^2 ≤ (29/100)*x^2 := by
    linarith only [first,mul_le_mul_of_nonneg_right m2 (sq_nonneg m),sq_nonneg x]
  have small : m^2 ≤ (1/10:ℝ) := by linarith only [coarse,x2]
  have fine : m≤13/25*x := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [first,mul_le_mul_of_nonneg_right small (sq_nonneg m),sq_nonneg x]
  have ql : 99/50*x ≤ q := by
    apply le_of_sq_le_sq _ q0
    linarith only [gradient,mul_le_mul_of_nonneg_right small (sq_nonneg m),coarse,sq_nonneg x]
  have b:=pow_le_pow_left₀ m0 fine 2
  refine ⟨fine,ql,?_,?_⟩ <;>
    linarith only [b,mul_le_mul_of_nonneg_right xc x0,ql,x0]

theorem force_test_lower {x q I : ℝ} (x0 : 0≤x) (xc : x≤14/25)
    (ql : 99/50*x ≤ q) (fourth : I ≤ (61/50*q)^2*x^2) :
    3/2+6*x^2 ≤ 3/2+3*x^2+q^2-I/2 := by
  linarith only [pow_le_pow_left₀ (show 0≤99/50*x by positivity) ql 2,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x0 xc 2) (sq_nonneg q), fourth,sq_nonneg x]

private theorem mobility_mono {x t : ℝ} (x0 : 0≤x) (xt : x≤t) :
    (1+x^2)^2*x*(3+12*t^2) ≤ (1+t^2)^2*t*(3+12*x^2) := by
  have tp:=x0.trans xt
  have g : 0≤1+(t-x)^2+t^2+x^2+
      (t^4+t^3*x+t^2*x^2+t*x^3+x^4)+8*t^2*x^2+4*t^2*x^2*(t^2+t*x+x^2) := by
    positivity
  linarith only [mul_nonneg (sub_nonneg.mpr xt) g]

theorem mobility_bound {x : ℝ} (x0 : 0≤x) (xc : x≤14/25) :
    (1+x^2)^2*(153/50*x+x^2) ≤ 13/25*(3+12*x^2) := by
  have b:=mobility_mono x0 xc
  have k:=mul_le_mul_of_nonneg_left xc (show 0≤(1+x^2)^2*x by positivity)
  linarith only [b,k,sq_nonneg x]

theorem support_bound {x : ℝ} (x0 : 0≤x) (xc : x≤14/25) :
    27/50 ≤ (1+x^2)*(1-791/1000*x-271/1000*x^2-338/1000*x^3) := by
  let t:ℝ:=14/25
  have tp : 0≤t := by norm_num [t]
  have p : 0≤791/1000-729/1000*(x+t)+1129/1000*t^2 := by
    dsimp only [t]
    linarith only [xc]
  have q := add_nonneg p (show 0≤1129/1000*(x^2+x*t)+
    271/1000*(x^3+x^2*t+x*t^2+t^3)+
    338/1000*(x^4+x^3*t+x^2*t^2+x*t^3+t^4) by positivity)
  have r:=mul_nonneg (show 0≤t-x from sub_nonneg.mpr xc) q
  dsimp only [t] at r
  linarith only [r]

end MigrationGeometry.Flow.TurnCenter
#print axioms MigrationGeometry.Flow.TurnCenter.mobility_bound
#print axioms MigrationGeometry.Flow.TurnCenter.support_bound
