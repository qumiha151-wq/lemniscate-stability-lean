import SolitonClassification.Minimum.Witness

/-! # The exact quartic oscillator in the arclength of Bernoulli's curve -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits


open ClosedSimilarity.BernoulliGeometry


def cycle := arc (2*π)
def M (s : ℝ) := height (angle s)
def V (s : ℝ) := BernoulliGeometry.slope (angle s)/3

theorem cycle_pos : 0 < cycle := Minimum.clock_pos

theorem M_d (s : ℝ) : HasDerivAt M (V s) s := by
  have h := (canonical_dk s).div_const 3
  simp only [curvature,show ∀ x : ℝ, 3*x/3=x by intro x;ring] at h
  exact h

theorem V_d (s : ℝ) : HasDerivAt V (-2*M s^3) s := by
  apply ((canonical_dv s).div_const 3).congr_deriv
  rw [curvature,M]
  ring

theorem M_c : Continuous M := continuous_iff_continuousAt.mpr fun s => (M_d s).continuousAt
theorem V_c : Continuous V := continuous_iff_continuousAt.mpr fun s => (V_d s).continuousAt

theorem M_p : Function.Periodic M cycle := by
  intro s;simp only [M,cycle,Minimum.clock_step,height,root,sin_add_two_pi,cos_add_two_pi]

theorem V_p : Function.Periodic V cycle := by
  intro s;simp only [V,cycle,Minimum.clock_step,BernoulliGeometry.slope,cos_add_two_pi]

theorem oval (s : ℝ) : M s^4+V s^2=1 := by
  let u := angle s
  have p := (root_pos u).ne'
  change (sin u/root u)^4+(6*cos u/(1+cos u^2)/3)^2=1
  rw [←root_sq]
  field_simp
  rw [show root u^4=(1+cos u^2)^2 by rw [←root_sq];ring]
  linear_combination 9*(sin u^2+1-cos u^2)*sin_sq_add_cos_sq u


theorem direction_exists {x y : ℝ} (h : x^2+y^2=1) :
    ∃ u, cos u=x ∧ sin u=y := by
  let z : ℂ := ⟨x,y⟩
  have h' : ‖z‖^2=1 := by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];exact (by simpa [z,sq] using h)
  have m : ‖z‖=1 := by nlinarith [norm_nonneg z]
  have n : z ≠ 0 := by intro w;rw [w,norm_zero] at m;norm_num at m
  exact ⟨z.arg,by rw [Complex.cos_arg n,m,div_one],by rw [Complex.sin_arg,m,div_one]⟩

theorem point_on_oval {m v : ℝ} (h : m^4+v^2=1) :
    ∃ s, M s=m ∧ V s=v := by
  let r := √(2/(1+m^2))
  have p : 0 < 1+m^2 := by positivity
  have rr : 0 < r := by unfold r;positivity
  have a : r^2=2/(1+m^2) := Real.sq_sqrt (by positivity)
  have b : 1+(v/(1+m^2))^2=r^2 := by
    rw [a]
    field_simp
    linarith
  have c : (v/(1+m^2))^2+(m*r)^2=1 := by
    rw [mul_pow,a]
    field_simp
    linarith
  obtain ⟨u,hu,ju⟩ := direction_exists c
  have e : root u=r := by
    have q := root_sq u
    rw [hu,b] at q
    nlinarith [root_pos u]
  refine ⟨arc u,?_,?_⟩
  · rw [M,angle_arc,height,ju,e];field_simp
  · rw [V,angle_arc,BernoulliGeometry.slope,hu,b,a];field_simp;ring

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.oval
#print axioms ClosedSimilarity.Limits.point_on_oval
