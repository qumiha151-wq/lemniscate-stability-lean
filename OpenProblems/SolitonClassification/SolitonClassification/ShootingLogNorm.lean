import SolitonClassification.CenteredLeafStress

noncomputable section
namespace ClosedSimilarity.ShootingEstimate

private theorem edge {c H x y:ℝ} (h:|c|≤H) : 2*c*x*y≤H*(x^2+y^2) := by
  have ha:0≤H:=(abs_nonneg c).trans h
  have s:2*abs x*abs y≤x^2+y^2 := by
    nlinarith only [sq_nonneg (abs x-abs y),sq_abs x,sq_abs y]
  calc
    _ ≤ |2*c*x*y| := le_abs_self _
    _ = abs c*(2*abs x*abs y) := by simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];ring
    _ ≤ H*(x^2+y^2) := mul_le_mul h s (by positivity) ha

/-- Upper logarithmic bound from five undirected edges, in the exact
weighted coordinates used in the two-dimensional shooting certificate. -/
theorem five_edge_log_norm {kv kp kq vp vq A B C D E μ x y p q:ℝ}
    (a:|kv|≤A) (b:|kp|≤B) (c:|kq|≤C) (d:|vp|≤D) (e:|vq|≤E)
    (r0:A+B+C≤μ) (r1:A+D+E≤μ) (r2:B+D≤μ) (r3:C+E≤μ) :
    2*kv*x*y+2*kp*x*p+2*kq*x*q+2*vp*y*p+2*vq*y*q≤μ*(x^2+y^2+p^2+q^2) := by
  have a0:=edge (x:=x) (y:=y) a
  have a1:=edge (x:=x) (y:=p) b
  have a2:=edge (x:=x) (y:=q) c
  have a3:=edge (x:=y) (y:=p) d
  have a4:=edge (x:=y) (y:=q) e
  nlinarith only [a0,a1,a2,a3,a4,
    mul_le_mul_of_nonneg_right r0 (sq_nonneg x),mul_le_mul_of_nonneg_right r1 (sq_nonneg y),
    mul_le_mul_of_nonneg_right r2 (sq_nonneg p),mul_le_mul_of_nonneg_right r3 (sq_nonneg q)]

/-- The exact difference of two polynomial profile-vector fields has
this symmetric quadratic form. The curvature-square coefficient is its
segment average, and midpoint mixed products cancel the skew P,Q block. -/
theorem field_difference {w:ℝ} (hw:w≠0) (k p q b x y u v:ℝ) :
    x*(2*y)+y*(-((k+x)^3-k^3)/4-u/(2*w)-b*v/(2*w))+
      u*(w*(-(k+x)*(q+v/w)+k*q))+v*(w*((k+x)*(p+u/w)-k*p)) =
    2*(1-((k+x)^2+(k+x)*k+k^2)/8)*x*y+
    2*(-w*(q+v/(2*w))/2)*x*u+2*(w*(p+u/(2*w))/2)*x*v+
    2*(-1/(4*w))*y*u+2*(-b/(4*w))*y*v := by
  field_simp [hw]
  ring

end ClosedSimilarity.ShootingEstimate
#print axioms ClosedSimilarity.ShootingEstimate.five_edge_log_norm
#print axioms ClosedSimilarity.ShootingEstimate.field_difference
