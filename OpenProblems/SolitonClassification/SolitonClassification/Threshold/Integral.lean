import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! # A quantitative one-sided criterion for periodic curvature -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Threshold

/-!
# A one-sided curvature criterion from a cubic correction

Here r is the reference scale, x is signed curvature, v is its first
arclength derivative, and y = 2 x'' + x³. The free scalar t will equal
v² / (x + 7r/8). Keeping it free makes the identity polynomial.
-/

def gap : ℝ := 59/32768

def height (r x : ℝ) := x + 7*r/8

def coeff (r x : ℝ) :=
  -x^3/2 + 9*r*x^2/8 - 3*r^2*x/4 - 15*r^3/8

def coeffD (r x : ℝ) := -3*x^2/2 + 9*r*x/4 - 3*r^2/4

def quad (r x : ℝ) := -5*x^2/8 + 19*r*x/32 + 9*r^2/8

def remainder (r z : ℝ) :=
  gap*r^4 + r*z*(61*r^2/4096 + r*z/2560 + 27/64*(z-3*r/4)^2)

def balance (r x y : ℝ) := y^2 - r^2*x*y - r^4*x^2 + r^6

def correction (r x v : ℝ) := coeff r x*v - 2*v^3/(3*height r x)

def changeRate (r x t y : ℝ) :=
  (coeff r x - 2*t)*(y-x^3)/2 + coeffD r x * height r x * t + 2*t^2/3

theorem square_identity (r x t y : ℝ) :
    balance r x y + changeRate r x t y =
      (y - x^3 + (x-r)*(7*x^2/2 + 37*r*x/8 + 15*r^2/8)/4 - t/2)^2 +
      5/12*(t + 6/5*(x-r)*quad r x)^2 + (x-r)^2*remainder r (height r x) := by
  unfold balance changeRate coeff coeffD quad remainder height gap
  ring

theorem one_sided {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ height r x) (t y : ℝ) :
    gap * r^4 * (x-r)^2 ≤ balance r x y + changeRate r x t y := by
  rw [square_identity, mul_comm (gap*r^4)]
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold remainder
  exact le_add_of_nonneg_right (by positivity)

end ClosedSimilarity.Threshold

namespace ClosedSimilarity.Threshold

theorem coeff_deriv (r : ℝ) {k : ℝ → ℝ} {u g : ℝ} (hk : HasDerivAt k g u) :
    HasDerivAt (fun s => coeff r (k s)) (coeffD r (k u) * g) u := by
  have p := (((((hk.pow 3).neg.div_const 2).add
    (((hk.pow 2).const_mul (9*r)).div_const 8)).sub
    ((hk.const_mul (3*r^2)).div_const 4)).sub_const (15*r^3/8))
  apply p.congr_deriv
  unfold coeffD
  ring

theorem correction_deriv {r u w f : ℝ} {k v : ℝ → ℝ}
    (hp : 0 < height r (k u))
    (hk : HasDerivAt k (v u*w) u)
    (hv : HasDerivAt v ((f-k u^3/2)*w) u) :
    HasDerivAt (fun s => correction r (k s) (v s))
      (changeRate r (k u) (v u^2 / height r (k u)) (2*f) * w) u := by
  have hd := ((hk.add_const (7*r/8)).const_mul 3)
  have nz : 3*height r (k u) ≠ 0 := by positivity
  have h := ((coeff_deriv r hk).mul hv).sub (((hv.pow 3).const_mul 2).div hd nz)
  apply h.congr_deriv
  change coeffD r (k u) * (v u*w) * v u + coeff r (k u) * ((f-k u^3/2)*w) -
    (2 * _ * (3 * height r (k u)) - 2 * v u^3 * _) / (3*height r (k u))^2 = _
  unfold changeRate
  field_simp
  ring

/-- The arclength density w may be nonconstant. Endpoints of k and v
must agree, while f is the free elastic force. -/
structure Jet (T : ℝ) (w k v f : ℝ → ℝ) : Prop where
  period : 0 < T
  speed : ∀ u, 0 < w u
  cw : Continuous w
  cf : Continuous f
  dk : ∀ u, HasDerivAt k (v u*w u) u
  dv : ∀ u, HasDerivAt v ((f u-k u^3/2)*w u) u
  ek : k T = k 0
  ev : v T = v 0

def mass (T : ℝ) (w g : ℝ → ℝ) := ∫ u in 0..T, g u * w u

namespace Jet

variable {T r : ℝ} {w k v f : ℝ → ℝ} (c : Jet T w k v f)
include c

theorem ck : Continuous k :=
  continuous_iff_continuousAt.mpr fun u => (c.dk u).continuousAt

theorem cv : Continuous v :=
  continuous_iff_continuousAt.mpr fun u => (c.dv u).continuousAt

end Jet

end ClosedSimilarity.Threshold

namespace ClosedSimilarity.Threshold

def rate (r : ℝ) (k v f : ℝ → ℝ) (u : ℝ) :=
  changeRate r (k u) (v u^2 / height r (k u)) (2*f u)

def loss (r : ℝ) (k f : ℝ → ℝ) (u : ℝ) :=
  balance r (k u) (2*f u)

namespace Jet

variable {T r : ℝ} {w k v f : ℝ → ℝ} (c : Jet T w k v f)
include c

theorem rate_continuous (h : ∀ u ∈ Icc 0 T, 0 < height r (k u)) :
    ContinuousOn (rate r k v f) (Icc 0 T) := by
  have hk := c.ck
  have hv := c.cv
  have hf := c.cf
  have ht : ContinuousOn (fun u => v u^2 / height r (k u)) (Icc 0 T) :=
    (hv.pow 2).continuousOn.div ((hk.add continuous_const).continuousOn)
      (fun u hu => (h u hu).ne')
  unfold rate changeRate coeff coeffD
  have he : Continuous (fun u => height r (k u)) := hk.add continuous_const
  fun_prop

theorem rate_zero (h : ∀ u ∈ Icc 0 T, 0 < height r (k u)) :
    mass T w (rate r k v f) = 0 := by
  have hi := ((c.rate_continuous h).mul c.cw.continuousOn).intervalIntegrable_of_Icc (μ := volume) c.period.le
  unfold mass
  erw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => correction r (k u) (v u))
    (f' := fun u => rate r k v f u * w u)
    (fun u hu => correction_deriv
      (h u (by rwa [uIcc_of_le c.period.le] at hu)) (c.dk u) (c.dv u)) hi]
  rw [c.ek,c.ev,sub_self]

theorem strict_side (hr : 0 < r) (h : ∀ u ∈ Icc 0 T, 0 < height r (k u)) :
    mass T w (fun u => gap*r^4*(k u-r)^2) ≤ mass T w (loss r k f) := by
  have hk := c.ck
  have hf := c.cf
  have hw := c.cw
  have ha : Continuous (loss r k f) := by unfold loss balance; fun_prop
  have hb : Continuous (fun u => gap*r^4*(k u-r)^2*w u) := by fun_prop
  have i1 := (ha.mul hw).intervalIntegrable (μ := volume) 0 T
  have i2 := ((c.rate_continuous h).mul hw.continuousOn).intervalIntegrable_of_Icc
    (μ := volume) c.period.le
  rw [←add_zero (mass T w (loss r k f)), ←c.rate_zero h]
  unfold mass
  erw [←intervalIntegral.integral_add i1 i2]
  apply intervalIntegral.integral_mono_on c.period.le (hb.intervalIntegrable _ _) (i1.add i2)
  intro u hu
  change gap*r^4*(k u-r)^2*w u ≤ loss r k f u*w u + rate r k v f u*w u
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (one_sided hr (h u hu).le _ _) (c.speed u).le

end Jet

end ClosedSimilarity.Threshold

namespace ClosedSimilarity.Threshold

def len (T : ℝ) (w : ℝ → ℝ) := ∫ u in 0..T, w u
def bend (T : ℝ) (w k : ℝ → ℝ) := mass T w (fun u => k u^2)
def diss (T : ℝ) (w f : ℝ → ℝ) := mass T w (fun u => f u^2)
def flux (T : ℝ) (w k f : ℝ → ℝ) := mass T w (fun u => k u*f u)
def momentGap (r L K B : ℝ) := gap*r^4*(B-2*r*K+r^2*L)
def momentLoss (r L B D P : ℝ) := 4*D-2*r^2*P-r^4*B+r^6*L

namespace Jet

variable {T r : ℝ} {w k v f : ℝ → ℝ} (c : Jet T w k v f)
include c

theorem gap_formula (r : ℝ) :
    mass T w (fun u => gap*r^4*(k u-r)^2) =
      momentGap r (len T w) (mass T w k) (bend T w k) := by
  have ck := c.ck
  have cw := c.cw
  have e (u : ℝ) : gap*r^4*(k u-r)^2*w u =
      gap*r^4 * ((k u^2*w u - 2*r*(k u*w u)) + r^2*w u) := by ring
  unfold momentGap len bend mass
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [e,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,intervalIntegral.integral_add]

theorem loss_formula (r : ℝ) :
    mass T w (loss r k f) =
      momentLoss r (len T w) (bend T w k) (diss T w f) (flux T w k f) := by
  have ck := c.ck
  have cf := c.cf
  have cw := c.cw
  have e (u : ℝ) : loss r k f u * w u =
      4*(f u^2*w u) - 2*r^2*(k u*f u*w u) - r^4*(k u^2*w u) + r^6*w u := by
    unfold loss balance
    ring
  unfold momentLoss len bend diss flux mass
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [e,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,intervalIntegral.integral_add]

open Filter Topology

/-- The endpoint x = -7r/8 is included by varying r after integration.
No division by zero occurs in passing to this endpoint. -/
theorem inequality (hr : 0 < r) (h : ∀ u ∈ Icc 0 T, -7*r/8 ≤ k u) :
    momentGap r (len T w) (mass T w k) (bend T w k) ≤
      momentLoss r (len T w) (bend T w k) (diss T w f) (flux T w k f) := by
  let A := fun t => momentGap t (len T w) (mass T w k) (bend T w k)
  let B := fun t => momentLoss t (len T w) (bend T w k) (diss T w f) (flux T w k f)
  have ca : Continuous A := by unfold A momentGap; fun_prop
  have cb : Continuous B := by unfold B momentLoss; fun_prop
  apply le_of_tendsto_of_tendsto
    (ca.continuousWithinAt (x := r) (s := Ioi r)) (cb.continuousWithinAt (x := r) (s := Ioi r))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hrt : r < t := ht
  have hd : ∀ u ∈ Icc 0 T, 0 < height t (k u) := by
    intro u hu
    unfold height
    linarith [h u hu]
  have hx := c.strict_side (hr.trans hrt) hd
  rw [c.gap_formula,c.loss_formula] at hx
  exact hx

end Jet

end ClosedSimilarity.Threshold

namespace ClosedSimilarity.Threshold

def separated (T : ℝ) (k : ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ u ∈ Icc 0 T, -7*r/8 ≤ k u) ∨ (∀ u ∈ Icc 0 T, k u ≤ 7*r/8)

namespace Jet

variable {T r : ℝ} {w k v f : ℝ → ℝ} (c : Jet T w k v f)
include c

theorem reversed : Jet T w (-k) (-v) (-f) := by
  refine ⟨c.period,c.speed,c.cw,c.cf.neg, fun u => ?_,fun u => ?_,?_,?_⟩
  · exact (c.dk u).neg.congr_deriv (by simp)
  · exact (c.dv u).neg.congr_deriv (by simp only [Pi.neg_apply]; ring)
  · simp [c.ek]
  · simp [c.ev]

/-- A sign-independent moment version, using only the absolute turn. -/
theorem estimate (hr : 0 < r) (h : separated T k r) :
    momentGap r (len T w) |mass T w k| (bend T w k) ≤
      momentLoss r (len T w) (bend T w k) (diss T w f) (flux T w k f) := by
  have hu (A B : ℝ) (hab : A ≤ B) :
      momentGap r (len T w) B (bend T w k) ≤ momentGap r (len T w) A (bend T w k) := by
    unfold momentGap gap
    gcongr
  cases h with
  | inl h => exact (hu _ _ (le_abs_self _)).trans (c.inequality hr h)
  | inr h =>
    have h' := c.reversed.inequality hr (fun u hu => by
      rw [Pi.neg_apply]
      linarith [h u hu])
    have he : mass T w (-k) = -mass T w k := by
      simp only [mass,Pi.neg_apply,neg_mul,intervalIntegral.integral_neg]
    have eb : bend T w (-k) = bend T w k := by simp [bend]
    have ed : diss T w (-f) = diss T w f := by simp [diss]
    have ep : flux T w (-k) (-f) = flux T w k f := by simp [flux]
    rw [he,eb,ed,ep] at h'
    exact (hu _ _ (neg_le_abs _)).trans h'

theorem constant_of_balance (hr : 0 < r) (h : ∀ u ∈ Icc 0 T, -7*r/8 ≤ k u)
    (eq : momentLoss r (len T w) (bend T w k) (diss T w f) (flux T w k f) ≤ 0) :
    ∀ u ∈ Icc 0 T, k u = r := by
  have hl := (c.inequality hr h).trans eq
  rw [←c.gap_formula] at hl
  have ck := c.ck
  have cw := c.cw
  have hpos : 0 < gap := by norm_num [gap]
  intro u hu
  by_contra hne
  have hd := sub_ne_zero.mpr hne
  have hp := c.speed u
  exact (intervalIntegral.integral_pos (f := fun s => gap*r^4*(k s-r)^2*w s)
    c.period (Continuous.continuousOn (by fun_prop))
    (fun s _ => mul_nonneg (by positivity) (c.speed s).le)
    ⟨u,hu,by positivity⟩).not_ge hl

end Jet

end ClosedSimilarity.Threshold

#print axioms ClosedSimilarity.Threshold.square_identity
#print axioms ClosedSimilarity.Threshold.one_sided
#print axioms ClosedSimilarity.Threshold.correction_deriv
#print axioms ClosedSimilarity.Threshold.Jet.rate_zero
#print axioms ClosedSimilarity.Threshold.Jet.strict_side
#print axioms ClosedSimilarity.Threshold.Jet.inequality
#print axioms ClosedSimilarity.Threshold.Jet.estimate
#print axioms ClosedSimilarity.Threshold.Jet.constant_of_balance
