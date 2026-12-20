import SolitonClassification.Ray.StepMaximum

/-! # Uniform escape from the scale of the incoming curvature -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Band

theorem growth {R a b c α : ℝ} {x : Shot} (z : Band x (R^3) a b c) (o : a ≤ b)
    (p : 1 ≤ R) (j : 0 < c) (l : c ≤ α) (u : α ≤ 1/8) (g : Gain α c)
    (d : 8*α*R^5 ≤ x.drop a) :
    6*α*R^5 + c*R^6*(b-a) ≤ x.drop b := by
  have r := zero_lt_one.trans_le p
  have f := step_maximum (f := x.drop) (M := c*(R^3)^2) (u := 1/R)
    (by positivity) o (fun s _ => (x.ddrop s).continuousAt.continuousWithinAt)
    (fun _ i => (z.sub i.1 le_rfl).loss i.2) (by
      intro s i h
      let v := x.frequency R s
      have t : R ≤ v := x.lower_frequency _ _
      have w := r.trans_le t
      have e := x.active p (j.trans_le l) u (z.radius s i).2 (d.trans h)
      refine ⟨1/v,⟨by positivity,one_div_le_one_div_of_le r t⟩,?_⟩
      intro k
      have y : 1 ≤ R^3*v := one_le_mul_of_one_le_of_one_le (one_le_pow₀ p) (p.trans t)
      have a1 : Step x (R^3) s v c :=
        ⟨z.sub i.1 k,w,pow_le_pow_left₀ r.le t 3,x.upper_stress _⟩
      simpa only [mul_assoc] using g x _ _ _ a1 y e)
  have n : 2*(c*(R^3)^2)*(1/R) = 2*c*R^5 := by field_simp
  linarith only [d,f,n,mul_le_mul_of_nonneg_right l (pow_nonneg r.le 5)]

theorem positive_stress {R a b c α : ℝ} {x : Shot} (z : Band x (R^3) a b c) (o : a ≤ b)
    (p : 1 ≤ R) (j : 0 < c) (l : c ≤ α) (u : α ≤ 1/8) (g : Gain α c)
    (d : 8*α*R^5 ≤ x.drop a) :
    3*α*R^2 + c/2*R^3*(b-a) ≤ ‖x.S b‖ := by
  have h := (z.growth o p j l u g d).trans (x.drop_bound _)
  have y := mul_le_mul_of_nonneg_left (z.radius b (right_mem_Icc.mpr o)).2 (norm_nonneg (x.S b))
  have r := zero_lt_one.trans_le p
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*R^3)
  linarith only [h,y]

end Band

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Band.growth
#print axioms ClosedSimilarity.Limits.Ray.Band.positive_stress
