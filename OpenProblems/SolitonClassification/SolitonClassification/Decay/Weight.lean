import SolitonClassification.Decay.Radial

/-! # A differentiable cutoff and pointwise absorption through small stress. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch ClosedSimilarity.Radius
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Decay

/-- The square of the positive part is differentiable through contact. -/
def hinge (x : ℝ) := max x 0*x
theorem hinge_eq (x : ℝ) : hinge x = (max x 0)^2 := by
  unfold hinge
  rcases le_total 0 x with l|l
  · rw [max_eq_left l,sq]
  rw [max_eq_right l,zero_mul,sq,zero_mul]

theorem dhinge (x : ℝ) : HasDerivAt hinge (2*max x 0) x := by
  rcases lt_trichotomy x 0 with l|r|p
  · rw [max_eq_right l.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds l] with y h
    simp only [hinge,max_eq_right (le_of_lt h),zero_mul]
  · subst x
    rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have h : Continuous (fun y : ℝ => max y 0) := by fun_prop
    have j : Tendsto (fun y : ℝ => max y 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [max_self] using (h.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=({0} : Set ℝ)ᶜ))
    apply j.congr'
    filter_upwards [self_mem_nhdsWithin] with y h
    have v : y ≠ 0 := h
    simp only [smul_eq_mul,hinge,zero_add,mul_zero,sub_zero]
    field_simp
  rw [max_eq_left p.le]
  have e : HasDerivAt (fun y : ℝ => y*y) (2*x) x := by
    apply ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_deriv
    ring
  apply e.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds p] with y h
  simp only [hinge,max_eq_left (le_of_lt h)]

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

def distance (s : ℝ) := max (z.Y s-100*z.h s) 0
def weight (s : ℝ) := hinge (z.Y s-100*z.h s)
def ws (s : ℝ) := 2*z.distance s*(z.Ys s-100*z.hs s)
def adjust (τ s : ℝ) := z.weight s*z.angle τ s
def changeRate (τ s : ℝ) := z.ws s*z.angle τ s+z.weight s*z.angularRate τ s

theorem dw (p : 0 < z.h s) : HasDerivAt z.weight (w*z.ws s) s := by
  apply ((dhinge _).comp s ((z.dY p).sub ((z.dh p).const_mul 100))).congr_deriv
  simp only [ws,distance,Pi.sub_apply]
  ring

theorem dadjust (q : 0 < τ) (p : 0 < z.h s) :
    HasDerivAt (z.adjust τ) (w*z.changeRate τ s) s := by
  apply ((z.dw p).mul (z.dangle q p)).congr_deriv
  unfold changeRate
  ring

theorem dist_bound (s) : |z.distance s| ≤ z.Y s := by
  have j : 0 ≤ z.distance s := le_max_right _ _
  rw [abs_of_nonneg j]
  exact max_le (by linarith [z.hnn s]) (z.Ynn s)
theorem weight_nn (s) : 0 ≤ z.weight s := by rw [weight,hinge_eq];positivity
theorem weight_bound (s) : |z.weight s| ≤ z.Y s^2 := by
  rw [abs_of_nonneg (z.weight_nn s),weight,hinge_eq]
  have j := pow_le_pow_left₀ (abs_nonneg _) (z.dist_bound s) 2
  rw [sq_abs] at j
  exact j

theorem weight_large (l : 200*z.h s ≤ z.Y s) : z.Y s^2/4 ≤ z.weight s := by
  rw [weight,hinge_eq,max_eq_left (by linarith [z.hnn s] : 0 ≤ z.Y s-100*z.h s)]
  linarith [pow_le_pow_left₀ (div_nonneg (z.Ynn s) (by norm_num : (0:ℝ) ≤ 2))
    (by linarith : z.Y s/2 ≤ z.Y s-100*z.h s) 2]

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

theorem ws_le (p : 0 < z.h s) : |z.ws s| * z.h s ≤ 204*z.Y s^2 := by
  have e := z.Yp p
  have u : |z.Ys s-100*z.hs s| * z.h s ≤ 102*z.Y s := by
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) p.le).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<100)]
    linarith [z.hs_le p,mul_le_mul_of_nonneg_right (z.Ys_le p) p.le,z.hY s]
  rw [ws,abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2),mul_assoc]
  have l := mul_le_mul (z.dist_bound s) u (by positivity) e.le
  linarith

theorem weight_rate (p : 0 < z.h s) (τ) :
    z.ws s*z.angle τ s*z.h s ≤ 500*z.Y s^2 := by
  linarith [mul_le_mul_of_nonneg_right
    (le_trans (le_abs_self _) (product_bound (le_refl |z.ws s|) (z.angle_le τ s))) p.le,
    z.ws_le p,sq_nonneg (z.Y s)]

namespace Zone
variable {z : Track w α θ} (m : z.Zone s)
include m

theorem valid (q : 0 < τ) (e : τ ≤ z.h s) (c : 100*z.h s ≤ z.Y s) :
    z.angularRate τ s ≤ 0 := by
  apply le_of_mul_le_mul_right _ (pow_pos m.hp 4)
  linarith [m.drop q e c,mul_pos (pow_pos q 2) m.yp]

theorem nonpos (q : 0 < τ) (e : τ ≤ z.h s) : z.weight s*z.angularRate τ s ≤ 0 := by
  rcases le_total (100*z.h s) (z.Y s) with l|l
  · exact mul_nonpos_of_nonneg_of_nonpos (z.weight_nn s) (m.valid q e l)
  rw [weight,hinge,max_eq_right (sub_nonpos.mpr l),zero_mul,zero_mul]
end Zone

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

namespace Scale
variable {z : Track w α θ} (m : z.Scale τ)
include m
theorem near (e : τ ≤ z.h s) (l : z.Y s ≤ 200*z.h s) :
    1500*z.remainder s ≤ τ*z.Y s^2 := by
  have j := m.zone e
  have i : 10^12*w ≤ τ*z.h s^2 := by
    linarith [m.tiny,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m.pos.le e 2) m.pos.le]
  have u : 1500*w*z.Y s ≤ τ*z.h s^3 := by
    linarith [mul_le_mul_of_nonneg_right i j.hp.le,mul_le_mul_of_nonneg_left l z.wp.le,
      mul_pos z.wp j.hp]
  rw [remainder,←mul_div_assoc,div_le_iff₀ (pow_pos j.hp 3)]
  linarith [mul_le_mul_of_nonneg_right u (sq_nonneg (z.Y s))]

theorem far (e : τ ≤ z.h s) (l : 200*z.h s ≤ z.Y s) :
    τ*(z.weight s*z.angularRate τ s)*z.h s+1500*z.remainder s ≤ 0 := by
  have j := m.zone e
  have u := j.drop m.pos e (by linarith [j.hp])
  have v := mul_le_mul_of_nonneg_left u (z.weight_nn s)
  have b := mul_le_mul_of_nonneg_right (z.weight_large l)
    (mul_nonneg (sq_nonneg τ) j.yp.le)
  have i : z.weight s*z.angularRate τ s*z.h s^4 ≤ -(τ^2*z.Y s^3)/320 := by
    linarith
  apply le_of_mul_le_mul_right _ (pow_pos j.hp 3)
  have r : z.remainder s*z.h s^3=w*z.Y s^3 := div_mul_cancel₀ _ (pow_pos j.hp 3).ne'
  linarith [mul_le_mul_of_nonneg_left i m.pos.le,
    mul_le_mul_of_nonneg_right m.tiny (pow_pos j.yp 3).le,mul_pos z.wp (pow_pos j.yp 3)]

theorem balance (e : τ ≤ z.h s) :
    τ*(z.weight s*z.angularRate τ s)*z.h s+1500*z.remainder s ≤ τ*z.Y s^2 := by
  rcases le_total (200*z.h s) (z.Y s) with l|l
  · exact (m.far e l).trans (mul_nonneg m.pos.le (sq_nonneg _))
  have j := m.zone e
  linarith [mul_nonpos_of_nonpos_of_nonneg (j.nonpos m.pos e) (mul_pos m.pos j.hp).le,
    m.near e l]
end Scale

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

/-- A bounded angular correction absorbs the loss of three powers
of the stress scale. No subdivision into fast cycles is required. -/
def total (τ s : ℝ) := z.W s+τ*z.adjust τ s
def totalRate (τ s : ℝ) := w*(z.Ws s+τ*z.changeRate τ s*z.h s)/z.h s

theorem dtotal (q : 0 < τ) (p : 0 < z.h s) :
    HasDerivAt (z.total τ) (z.totalRate τ s) s := by
  apply ((z.dW p).add ((z.dadjust q p).const_mul τ)).congr_deriv
  unfold totalRate
  field_simp

theorem total_periodic (τ) : Function.Periodic (z.total τ) z.period := by
  intro s
  simp only [total,W,angular,Q,L,M,C,D,P,num,Quad.val,A,E,adjust,angle,J,
    weight,U,V,u,z.ph s,z.pY s,z.pk s,z.pv s,z.pF s,z.pG s]

namespace Scale
variable {z : Track w α θ} (m : z.Scale τ)
include m

theorem decrease (e : τ ≤ z.h s) : z.totalRate τ s ≤ -w*g α θ*z.h s := by
  have j := m.zone e
  have v := mul_le_mul_of_nonneg_left (z.weight_rate j.hp τ) m.pos.le
  have u := mul_le_mul_of_nonneg_right m.small (sq_nonneg (z.Y s))
  have d : z.Ws s+τ*z.changeRate τ s*z.h s ≤ -g α θ*z.h s^2 := by
    unfold changeRate
    linarith [m.balance e,z.Ws_bound j.hp,mul_nonneg z.gp.le (sq_nonneg (z.Y s)),
      mul_le_mul_of_nonneg_left (z.hh s) z.gp.le]
  rw [totalRate,div_le_iff₀ j.hp]
  linarith [mul_le_mul_of_nonneg_left d z.wp.le]
theorem strict (e : τ ≤ z.h s) : z.totalRate τ s < 0 :=
  (m.decrease e).trans_lt (by
    have i := mul_pos (mul_pos z.wp z.gp) (m.zone e).hp
    linarith)
end Scale

end Track

end ClosedSimilarity.Decay

#print axioms ClosedSimilarity.Decay.dhinge
#print axioms ClosedSimilarity.Decay.Track.dadjust
#print axioms ClosedSimilarity.Decay.Track.weight_large
#print axioms ClosedSimilarity.Decay.Track.ws_le
#print axioms ClosedSimilarity.Decay.Track.weight_rate
#print axioms ClosedSimilarity.Decay.Track.Zone.nonpos
#print axioms ClosedSimilarity.Decay.Track.Scale.near
#print axioms ClosedSimilarity.Decay.Track.Scale.far
#print axioms ClosedSimilarity.Decay.Track.Scale.balance
#print axioms ClosedSimilarity.Decay.Track.total_periodic
#print axioms ClosedSimilarity.Decay.Track.Scale.decrease
