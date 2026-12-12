import LengthGrowth.ActualFlow.StressPhaseMoments

noncomputable section
namespace LengthGrowth.StressPhase

/-- Localization of the oscillator residual gives the cubic measure bound
after optimizing the freely chosen stress threshold. -/
theorem localized_cubic {r l a m C:ℝ} (hr:0≤r) (hl:0≤l) (ha:0≤a) (hc:0<C)
    (square : a^2 ≤ l*m) (bound : ∀ h : ℝ, 0 < h → r ≤ C*(h^2*l+a/h)) :
    r^3≤8*C^3*l^2*m := by
  rcases eq_or_lt_of_le hl with zl|pl
  · subst l
    have az:a=0:=by nlinarith [sq_nonneg a]
    have b:=bound 1 zero_lt_one
    rw [az] at b
    simp at b
    rw [le_antisymm b hr]
    ring_nf
    exact le_rfl
  have pm:0≤m:=nonneg_of_mul_nonneg_right ((sq_nonneg a).trans square) pl
  rcases eq_or_lt_of_le hr with zr|pr
  · subst r;simp;positivity
  let h:=Real.sqrt (r/(2*C*l))
  have ph:0<h:=Real.sqrt_pos.mpr (by positivity)
  have hs:h^2=r/(2*C*l):=Real.sq_sqrt (by positivity)
  have bh:=bound h ph
  rw [hs] at bh
  have hh:2*C*l*h^2=r:=by
    linear_combination (eq_div_iff (by positivity : 2*C*l≠0)).mp hs
  have bo:r*h≤2*C*a:=by
    have d:r/(2*C*l)*l=r/(2*C):=by field_simp [hc.ne',pl.ne']
    rw [d] at bh
    field_simp [hc.ne',ph.ne'] at bh
    nlinarith
  have sqb:=sq_le_sq' (by nlinarith [mul_nonneg hr ph.le,mul_nonneg hc.le ha]) bo
  calc
    r^3=2*C*l*(r*h)^2:=by linear_combination -r^2*hh
    _≤2*C*l*(2*C*a)^2:=mul_le_mul_of_nonneg_left sqb (by positivity)
    _=8*C^3*l*a^2:=by ring
    _≤8*C^3*l*(l*m):=mul_le_mul_of_nonneg_left square (by positivity)
    _=_:=by ring

/-- The physical Cauchy and energy laws bound the logarithmic growth
accumulated at times of nonnegligible normalized force. -/
theorem normalized_record_cost {E D L v:ℝ} (e:0<E) (d:0≤D) (l:0<L)
    (speed:v^2≤2*E*D):
    Real.sqrt (D*L^2/(8*E^3))*(max v 0/L)≤D/(2*E) := by
  let a:=Real.sqrt (D*L^2/(8*E^3))
  have ha:0≤a:=Real.sqrt_nonneg _
  have sq:a^2=D*L^2/(8*E^3):=Real.sq_sqrt (by positivity)
  have key:a^2*(8*E^3)=D*L^2:=(eq_div_iff (by positivity)).mp sq
  rcases le_total v 0 with n|z
  · rw [max_eq_right n,zero_div,mul_zero];positivity
  rw [max_eq_left z]
  change a*(v/L)≤_
  apply (le_div_iff₀ (by positivity : 0<2*E)).mpr
  rw [div_eq_mul_inv]
  have product: (a*v*(2*E))^2≤(D*L)^2:=by
    have comp:=mul_le_mul_of_nonneg_left speed (show 0≤a^2*(4*E^2) by positivity)
    nlinarith only [comp,congrArg (fun x:ℝ=>D*x) key]
  have comp:a*v*(2*E)≤D*L:=by nlinarith [mul_nonneg d l.le,sq_nonneg (a*v*(2*E)+D*L)]
  field_simp [l.ne']
  nlinarith only [comp]

end LengthGrowth.StressPhase
#print axioms LengthGrowth.StressPhase.localized_cubic
#print axioms LengthGrowth.StressPhase.normalized_record_cost
