import LengthGrowth.LongChords.ChordCriterion

/-! # A free-seam development criterion for length growth -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


def Develop (r : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ s, HasDerivAt δ (c.curvature s - sin (δ s)/r) s

def loss (r a : ℝ) (δ : ℝ → ℝ) :=
  (∫ s in a..a+c.period, 1-cos (δ s))/r

def edge (r : ℝ) (δ : ℝ → ℝ) (s : ℝ) := bend c r s*sin (δ s)

def flux (r : ℝ) (δ : ℝ → ℝ) (s : ℝ) := r*c.curvature₁ s*sin (δ s) +
  bend c r s*(cos (δ s)*(c.curvature s-sin (δ s)/r))

variable {c} {δ : ℝ → ℝ}
theorem Develop.cont (p : Develop c r δ) : Continuous δ :=
  continuous_iff_continuousAt.mpr fun s => (p s).continuousAt

theorem Develop.deriv (p : Develop c r δ) (s : ℝ) :
    HasDerivAt (edge c r δ) (flux c r δ s) s :=
  ((c.curvature_deriv s).const_mul r).mul (p s).sin

theorem Develop.flux_cont (p : Develop c r δ) : Continuous (flux c r δ) := by
  have := p.cont
  have := c.curvature₁_continuous
  have := c.curvature_continuous
  unfold flux
  fun_prop

theorem Develop.bounds (p : Develop c r δ) (l : 0<r) (a : ℝ) :
    0 ≤ loss c r a δ ∧ loss c r a δ ≤ 2*(c.period/r) := by
  have := p.cont
  have i : IntervalIntegrable (fun s => 1-cos (δ s)) volume a (a+c.period) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := le_add_of_nonneg_right (a:=a) c.period_pos.le
  constructor
  · exact div_nonneg (intervalIntegral.integral_nonneg h
      (fun s _ => sub_nonneg.mpr (Real.cos_le_one _))) l.le
  have z := intervalIntegral.integral_mono_on h i (intervalIntegrable_const (c:=(2:ℝ)))
    (fun s _ => by linarith only [Real.neg_one_le_cos (δ s)])
  rw [intervalIntegral.integral_const,smul_eq_mul] at z
  unfold loss
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [z]) l.le

theorem Window.edge_bound (p : Window c r W) (δ : ℝ → ℝ) (s : ℝ) : |edge c r δ s|≤W := by
  rw [edge,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (p.abs s)

theorem Window.angle (p : Window c r W) (δ : ℝ → ℝ) (s : ℝ) :
    24*W*(bend c r s^2-r*flux c r δ s) ≤
      budget c r W s + 600*W^2*(1-cos (δ s)) := by
  have h := p.pos
  have i : (-sin (δ s))^2≤2*(1-cos (δ s)) := by
    linarith only [sin_sq_add_cos_sq (δ s),sq_nonneg (1-cos (δ s))]
  rw [sub_eq_add_neg,←one_mul (bend c r s^2)]
  apply pointwise (a:=-cos (δ s)) p.big (p.cap s) zero_le_one le_rfl
    (by rw [abs_neg];exact abs_cos_le_one _) i
  unfold flux bend slope
  field_simp
  ring
end Test

end

/-! ## An integrated angle test with free initial point and free initial value -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


variable {c} {δ : ℝ → ℝ}
theorem Window.by_angle (p : Window c r W) (d : Develop c r δ)
    (b : loss c r a δ ≤ B) : r*c.energy ≤ (20*B+2)*W := by
  have h := p.pos
  have w : 0<W := by linarith only [p.big]
  have pc := d.cont
  have i := intervalIntegral.integral_mono_on (μ:=volume)
    (le_add_of_nonneg_right (a:=a) c.period_pos.le)
    (by have := d.flux_cont;apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop) (fun s _ => p.angle δ s)
  have per : Function.Periodic (fun s => bend c r s^2) c.period := fun s => by
    simp only [bend_per c r s]
  have q : IntervalIntegrable (flux c r δ) volume a (a+c.period) := d.flux_cont.intervalIntegrable a (a+c.period)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
      (by have := d.flux_cont;apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d.deriv s) q,
    per.intervalIntegral_add_eq a 0,zero_add,bending,
    intervalIntegral.integral_add ((budget_cont c r W).intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul] at i
  have j := mul_le_mul_of_nonneg_left ((div_le_iff₀ h).mp b) (show 0≤600*W^2 by positivity)
  have z := i.trans (add_le_add (p.total a) j)
  have y : edge c r δ (a+c.period)-edge c r δ a ≤ 2*W := by
    linarith only [(abs_le.mp (p.edge_bound δ a)).1,(abs_le.mp (p.edge_bound δ (a+c.period))).2]
  have bp := (d.bounds h a).1.trans b
  apply le_of_mul_le_mul_left (a:=43*W*r) _ (by positivity)
  linarith only [z,mul_le_mul_of_nonneg_left y (show 0≤24*W*r by positivity),
    show 0≤W^2*r by positivity,show 0≤W^2*r*B by positivity]
end Test

end

/-! ## One uniformly bounded choice per time suffices -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}

namespace Trajectory
open FreeElasticScalar Test
variable (f : ForwardImmersion)
def DevelopmentBound : Prop :=
  ∃ B : ℝ, ∀ t (h : 1≤t), ∃ a δ,
    Develop (slice f (zero_le_one.trans h)) (fourthRoot t) δ ∧
    loss (slice f (zero_le_one.trans h)) (fourthRoot t) a δ ≤ B

def UniformLoss : Prop :=
  ∃ B : ℝ, ∀ t (h : 1≤t) a δ,
    Develop (slice f (zero_le_one.trans h)) (fourthRoot t) δ →
    loss (slice f (zero_le_one.trans h)) (fourthRoot t) a δ ≤ B

theorem from_development (hf : f.IsNormalFEF) (hyp : DevelopmentBound f) :
    f.HasQuarterLengthBound := by
  obtain ⟨B,z⟩ := hyp
  apply from_windows f hf (K:=20*B+2)
  intro t ht W p
  obtain ⟨a,δ,d,b⟩ := z t ht
  simpa only [energy] using p.by_angle d b

theorem all_angles (hyp : f.HasQuarterLengthBound) : UniformLoss f := by
  obtain ⟨K,k⟩ := scaled_length f hyp
  refine ⟨2*K,fun t h a δ d => ?_⟩
  exact (d.bounds (fourthRoot_pos (zero_lt_one.trans_le h)) a).2.trans
    (mul_le_mul_of_nonneg_left (k t h) (by norm_num))
end Trajectory

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Test.Window.angle
#print axioms LengthGrowth.LongChords.Test.Window.by_angle
#print axioms LengthGrowth.LongChords.Trajectory.from_development
#print axioms LengthGrowth.LongChords.Trajectory.all_angles
