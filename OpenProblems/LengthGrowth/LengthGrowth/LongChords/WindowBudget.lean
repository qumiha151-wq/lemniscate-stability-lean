import Mathlib.MeasureTheory.Integral.Prod
import LengthGrowth.ActualFlow.GrowthEquivalence
import LengthGrowth.ActualFlow.AveragedEnergyDecay

/-! # Scaled force, slope and compact averaging -/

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


def bend (r s : ℝ) := r*c.curvature s
def slope (r s : ℝ) := r^2*c.curvature₁ s
@[fun_prop] theorem cb (r : ℝ) : Continuous (bend c r) :=
  continuous_const.mul c.curvature_continuous
@[fun_prop] theorem cs (r : ℝ) : Continuous (slope c r) :=
  continuous_const.mul c.curvature₁_continuous
theorem bend_per (r : ℝ) : Function.Periodic (bend c r) c.period := by
  intro s;simp only [bend,c.curvature_periodic s]
theorem slope_per (r : ℝ) : Function.Periodic (slope c r) c.period := by
  intro s;simp only [slope,c.curvature₁_periodic s]

/-- A single algebraic estimate for both integrations by parts.
The two tests will make the final term an exact derivative. -/
theorem pointwise {d : ℝ} (w : 1≤W) (cap : k^2≤W) (t0 : 0≤t) (t1 : t≤1)
    (a1 : |a|≤1) (i : y^2≤2*(1-x))
    (h : d=(a*k+t*v)*y-t*k^2*x) :
    24*W*(t*k^2+d) ≤ W*k^2 + v^2 + 600*W^2*(1-x) := by
  have q : 0≤1-x := by linarith only [i,sq_nonneg y]
  have ww : 0≤W := by linarith
  have z : t*k^2≤W := (mul_le_of_le_one_left (sq_nonneg _) t1).trans cap
  have m : (24*W)*(a*k*y) ≤ W*k^2+144*W*y^2 := by
    have r : a^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) a1 2
    linarith only [mul_nonneg ww (sq_nonneg (k-12*a*y)),
      mul_le_mul_of_nonneg_right r (show 0≤W*y^2 by positivity)]
  have n : (24*W)*(t*v*y) ≤ v^2+144*W^2*y^2 := by
    linarith only [sq_nonneg (v-12*t*W*y),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 t1 2) (show 0≤W^2*y^2 by positivity)]
  have y1 : W*y^2≤W^2*y^2 := by
    exact mul_le_mul_of_nonneg_right (by nlinarith only [w]) (sq_nonneg _)
  rw [h]
  linarith only [m,n,y1,mul_le_mul_of_nonneg_left i (sq_nonneg W),
    mul_le_mul_of_nonneg_left z (show 0≤W*(1-x) from mul_nonneg ww q)]

end Test

end

/-! ## Peak curvature in units of the test length -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


structure Window (c : ClosedFrenetCurve) (r W : ℝ) : Prop where
  pos : 0 < r
  high : 1 ≤ r*c.energy
  slow : r^4*c.dissipation ≤ c.energy
  big : 1 ≤ W
  cap : ∀ s, bend c r s^2≤W
  cube : W^3 ≤ 16777216*(r*c.energy)^2

theorem select (l : 0<r) (a : 1≤r*c.energy) (b : r^4*c.dissipation≤c.energy) :
    ∃ W, Window c r W := by
  have i : Continuous (fun s => bend c r s^2) := by fun_prop
  obtain ⟨s,_,h⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr c.period_pos.le) i.continuousOn
  refine ⟨max 1 (bend c r s^2),l,a,b,le_max_left _ _,fun t => ?_,?_⟩
  · obtain ⟨x,hx,j⟩ := (bend_per c r).exists_mem_Ico₀ c.period_pos t
    rw [j]
    exact (h (mem_Icc_of_Ico hx)).trans (le_max_right _ _)
  · have v := c.energy_dissipation_controls_curvature s
    rw [show |c.curvature s|^6=(|c.curvature s|^2)^3 by ring,sq_abs] at v
    rcases le_total 1 (bend c r s^2) with w|w
    · rw [max_eq_right w,bend]
      linarith only [mul_le_mul_of_nonneg_left v (show 0≤r^6 by positivity),
        mul_le_mul_of_nonneg_left b (show 0≤r^2*c.energy by have := c.energy_pos;positivity)]
    · rw [max_eq_left w]
      nlinarith only [a]

theorem Window.abs {c : ClosedFrenetCurve} (p : Window c r W) (s : ℝ) :
    |bend c r s|≤W := by
  apply le_of_sq_le_sq _ (by linarith only [p.big])
  rw [sq_abs]
  nlinarith only [p.cap s,p.big]

theorem Window.cost {c : ClosedFrenetCurve} (p : Window c r W) (j : r*c.energy ≤ K*W) :
    r*c.energy ≤ 16777216*K^3 := by
  have b : 0<W := by linarith only [p.big]
  have v : 0<r*c.energy := by linarith only [p.high]
  have k : 0<K := pos_of_mul_pos_left (v.trans_le j) b.le
  apply le_of_mul_le_mul_right (a:=(r*c.energy)^2) _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left p.cube (pow_nonneg k.le 3),
    pow_le_pow_left₀ v.le j 3]

end Test

end

/-! ## Gradient and energy integrals on a period -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


theorem bending (r : ℝ) :
    (∫ s in 0..c.period, bend c r s^2)=2*r^2*c.energy := by
  simp only [bend,mul_pow,intervalIntegral.integral_const_mul,ClosedFrenetCurve.energy]
  ring

theorem slope_formula (r : ℝ) :
    (∫ s in 0..c.period, slope c r s^2) =
      ∫ s in 0..c.period, bend c r s^4/2-r^4*(c.curvature s*c.force s) := by
  have := c.curvature_continuous
  have := c.force_continuous
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_div]
  simp only [slope,bend,mul_pow,intervalIntegral.integral_const_mul]
  have i := c.curvature_gradient_identity
  unfold ClosedFrenetCurve.curvatureGradientSquare at i
  linear_combination r^4*i

variable {c}
theorem Window.gradient (p : Window c r W) :
    (∫ s in 0..c.period, slope c r s^2) ≤ 3*W*r^2*c.energy := by
  have a (s) : bend c r s^4/2-r^4*(c.curvature s*c.force s) ≤
      ((W+1)/2)*bend c r s^2+(r^6/2)*c.force s^2 := by
    have i := mul_le_mul_of_nonneg_right (p.cap s) (sq_nonneg (bend c r s))
    unfold bend at *
    linarith only [i,sq_nonneg (r*c.curvature s+r^3*c.force s)]
  have := c.curvature_continuous
  have := c.force_continuous
  have i := intervalIntegral.integral_mono_on (μ:=volume) c.period_pos.le
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop) (fun s _ => a s)
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,bending] at i
  have g := p.slow
  unfold ClosedFrenetCurve.dissipation at g
  have y := c.energy_pos
  rw [slope_formula]
  linarith only [i,mul_le_mul_of_nonneg_left g (sq_nonneg r),
    mul_le_mul_of_nonneg_right p.big (show 0≤r^2*c.energy by positivity),
    show 0≤r^2*c.energy by positivity]

def budget (c : ClosedFrenetCurve) (r W s : ℝ) :=
  W*bend c r s^2+slope c r s^2

@[fun_prop] theorem budget_cont (c : ClosedFrenetCurve) (r W : ℝ) :
    Continuous (budget c r W) := by unfold budget;fun_prop

theorem budget_per (c : ClosedFrenetCurve) (r W : ℝ) :
    Function.Periodic (budget c r W) c.period := by
  intro s; simp only [budget,bend_per c r s,slope_per c r s]

theorem Window.total (p : Window c r W) (s : ℝ) :
    (∫ x in s..s+c.period, budget c r W x) ≤ 5*W*r^2*c.energy := by
  rw [(budget_per c r W).intervalIntegral_add_eq s 0,zero_add]
  unfold budget
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,bending]
  linarith only [p.gradient]

end Test

end

/-! ## Integrating moving windows by interchanging two compact integrals -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


def scan (r : ℝ) (w g : ℝ → ℝ) (a : ℝ) :=
  ∫ s in (0:ℝ)..1, w s*g (a+r*s)

variable {w g : ℝ → ℝ}

theorem scan_joint (r : ℝ) (cw : Continuous w) (cg : Continuous g) :
    Continuous (Function.uncurry (fun a s => w s*g (a+r*s))) := by
  change Continuous (fun z : ℝ×ℝ => w z.2*g (z.1+r*z.2))
  fun_prop

@[fun_prop] theorem scan_cont (r : ℝ) (cw : Continuous w) (cg : Continuous g) :
    Continuous (scan r w g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun a s => w s*g (a+r*s)) (scan_joint r cw cg) continuous_const

theorem scan_integral (r : ℝ) (cw : Continuous w) (cg : Continuous g)
    (pg : Function.Periodic g c.period) :
    (∫ a in 0..c.period, scan r w g a) =
      (∫ s in (0:ℝ)..1, w s)*(∫ s in 0..c.period, g s) := by
  let F (a s : ℝ) := w s*g (a+r*s)
  have i : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 c.period)).prod (volume.restrict (Ioc 0 (1:ℝ)))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) (scan_joint r cw cg).continuousOn).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have j (s) : (∫ a in 0..c.period, F a s) = w s*(∫ a in 0..c.period, g a) := by
    unfold F
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right g,
      zero_add,add_comm c.period,pg.intervalIntegral_add_eq (r*s) 0,zero_add]
  have b := integral_integral_swap i
  simp_rw [←intervalIntegral.integral_of_le c.period_pos.le,
    ←intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)] at b
  rw [show (∫ a in 0..c.period, scan r w g a)=_ from b]
  simp_rw [j]
  rw [intervalIntegral.integral_mul_const]

def tent (s : ℝ) := s*(1-s)

@[fun_prop] theorem tent_cont : Continuous tent := by unfold tent;fun_prop
theorem tent_deriv (s : ℝ) : HasDerivAt tent (1-2*s) s := by
  apply ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv
  ring

theorem tent_area : (∫ s in (0:ℝ)..1, tent s) = 1/6 := by
  have d (s : ℝ) : HasDerivAt (fun x => x^2/2-x^3/3) (tent s) s := by
    apply ((((hasDerivAt_id' s).pow 2).div_const 2).sub
      (((hasDerivAt_id' s).pow 3).div_const 3)).congr_deriv
    unfold tent;norm_num;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    (tent_cont.intervalIntegrable _ _)]
  norm_num

end Test

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Test.pointwise
#print axioms LengthGrowth.LongChords.Test.select
#print axioms LengthGrowth.LongChords.Test.Window.cost
#print axioms LengthGrowth.LongChords.Test.Window.gradient
#print axioms LengthGrowth.LongChords.Test.Window.total
#print axioms LengthGrowth.LongChords.Test.scan_integral
#print axioms LengthGrowth.LongChords.Test.tent_area
