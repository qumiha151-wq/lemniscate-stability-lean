import SolitonClassification.AxisRatio

noncomputable section
namespace ClosedSimilarity.SlowStress

/-- Expansion of the weighted three by three determinant of oscillator moments. -/
theorem oscillator_det (g : ℝ) :
    g*(3*g/5*(7*g/15)-(5/21)^2) - 1/3*(1/3*(7*g/15)-5/21*(3*g/5))
    + (3*g/5)*(1/3*(5/21)-(3*g/5)^2)=g*(8/125*g^2-88/6615) := by ring

theorem split_window {g h : ℝ} (gp : 0<g) (hh : 0≤h)
    (pos : 0<g*(8/125*g^2-88/6615)) :
    driftSlope g < driftOffset g h := by
  have pos' := pos_of_mul_pos_right pos gp.le
  have key : 0<119*g^2-23 := by linarith only [pos']
  unfold driftSlope driftOffset
  linarith only [hh,mul_pos gp key]

/-- The quadratic governing the reflected angle has two distinct simple
roots for each level between its vertex and its circular endpoint.
The overall positive prefactor is absorbed into d. -/
theorem two_ratios {B D d : ℝ} (bp : 0<B) (gap : B<D)
    (lower : -(D+B)^2 < 4*B*d) (upper : d < -D) :
    ∃ t s, t∈Set.Ioo (0:ℝ) 1 ∧ s∈Set.Ioo (0:ℝ) 1 ∧ t≠s ∧
      (1+ellipseVariable t)*(-D+B*ellipseVariable t)=d ∧
      (1+ellipseVariable s)*(-D+B*ellipseVariable s)=d ∧
      2*B*ellipseVariable t+B-D<0 ∧ 0<2*B*ellipseVariable s+B-D := by
  let r := Real.sqrt ((D+B)^2+4*B*d)
  have disc : 0<(D+B)^2+4*B*d := by linarith only [lower]
  have rp : 0<r:=Real.sqrt_pos.2 disc
  have re : r^2=(D+B)^2+4*B*d:=Real.sq_sqrt disc.le
  have rg : r<D-B := by
    by_contra! h
    have hsq:=pow_le_pow_left₀ (sub_nonneg.mpr gap.le) h 2
    linarith only [re,hsq,mul_lt_mul_of_pos_left upper bp]
  have den : 0<2*B := by positivity
  obtain ⟨t,⟨ht,te⟩,_⟩ := ellipse_surjective
    (div_pos (sub_pos.mpr rg) den)
  obtain ⟨s,⟨hs,se⟩,_⟩ := ellipse_surjective
    (div_pos (add_pos (sub_pos.mpr gap) rp) den)
  have tm : 2*B*ellipseVariable t+B-D = -r := by
    linarith only [(eq_div_iff den.ne').mp te]
  have sp : 2*B*ellipseVariable s+B-D = r := by
    linarith only [(eq_div_iff den.ne').mp se]
  have root (y : ℝ) (eq : (2*B*y+B-D)^2=r^2) : (1+y)*(-D+B*y)=d := by
    apply mul_left_cancel₀ den.ne'
    linarith only [eq,re]
  refine ⟨t,s,ht,hs,?_,root _ (by rw [tm,neg_sq]),root _ (by rw [sp]),?_,?_⟩
  · intro eq
    rw [eq] at tm
    linarith only [tm,sp,rp]
  · linarith only [tm,rp]
  · linarith only [sp,rp]

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.two_ratios
