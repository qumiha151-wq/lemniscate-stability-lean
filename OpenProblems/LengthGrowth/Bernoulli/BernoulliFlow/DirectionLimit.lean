import BernoulliFlow.PeriodicLimit

/-! # Identification of the limiting unit direction by a complex quotient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

def quotient (c : ForwardImmersion) (b t x : ℝ) := dir c t x/modelT (x+b)

theorem dir_p (c : ForwardImmersion) (t : ℝ) : Function.Periodic (dir c t) tau := by
  intro x;unfold dir labelAt
  rw [add_right_comm,point_period,tangent_periodic (smooth c t) (periodic c t)]

theorem pos_p (c : ForwardImmersion) (t : ℝ) : Function.Periodic (pos c t) tau := by
  intro x;unfold pos labelAt
  rw [add_right_comm,point_period,periodic c t]

theorem quotient_p (c : ForwardImmersion) (b t : ℝ) :
    Function.Periodic (quotient c b t) tau := by
  intro x;unfold quotient;rw [dir_p c t,add_right_comm,t_period]

theorem quotient_unit (c : ForwardImmersion) (b t x : ℝ) : ‖quotient c b t x‖=1 := by
  rw [quotient,norm_div,modelT_unit,dir_unit,div_one]

theorem quotient_d (c : ForwardImmersion) (b t x : ℝ) :
    HasDerivAt (quotient c b t)
      (((bend c t x-K (x+b):ℝ):ℂ)*(Complex.I*quotient c b t x)) x := by
  apply ((dir_space c t x).div (aligned_modelT b x) (modelT_ne _)).congr_deriv
  dsimp only [quotient]
  rw [Complex.ofReal_sub]
  field_simp [modelT_ne (x+b)]

variable {b : ℝ}

theorem Aligned.direction (h : Aligned c b) (a : Inside c s) :
    ∃ u : ℂ, ‖u‖=1 ∧ TendstoUniformly (dir c) (fun x => u*modelT (x+b)) atTop := by
  obtain ⟨T,l⟩ := a.dir_limit
  let u := T 0/modelT (0+b)
  have q0 : Tendsto (fun t => quotient c b t 0) atTop (𝓝 u) :=
    (l.tendsto_at 0).div tendsto_const_nhds (modelT_ne _)
  have q : TendstoUniformly (quotient c b) (fun _ => u) atTop := by
    apply periodic_uniform (quotient_p c b) (quotient_d c b) _ q0
    intro ε ep
    filter_upwards [Metric.tendstoUniformly_iff.mp h ε ep] with t k
    intro x
    have y := k x
    rw [dist_comm,Real.dist_eq] at y
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,quotient_unit,
      Complex.norm_I,mul_one,mul_one]
    exact y
  refine ⟨u,tendsto_nhds_unique q0.norm (by simp only [quotient_unit];exact tendsto_const_nhds),?_⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendstoUniformly_iff.mp q ε ep] with t k
  intro x
  have y := k x
  rw [dist_eq_norm] at y ⊢
  rw [show u*modelT (x+b)-dir c t x=(u-quotient c b t x)*modelT (x+b) by
    rw [sub_mul,quotient,div_mul_cancel₀ _ (modelT_ne _)],norm_mul,modelT_unit,mul_one]
  exact y
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Aligned.direction
