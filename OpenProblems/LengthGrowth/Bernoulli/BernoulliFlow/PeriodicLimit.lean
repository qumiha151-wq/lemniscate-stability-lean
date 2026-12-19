import BernoulliFlow.ReferencePosition

/-! # From derivative bounds to a uniform statement on the whole line -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem periodic_gap {f g : ℝ → E} {M : ℝ} (p : Function.Periodic f tau)
    (d : ∀ x,HasDerivAt f (g x) x) (b : ∀ x, ‖g x‖ ≤ M) (x : ℝ) :
    ‖f x-f 0‖ ≤ M*tau := by
  obtain ⟨z,i,e⟩ := p.exists_mem_Ico tp x 0
  rw [zero_add] at i
  have l := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=tau) (f:=f) (f':=g)
    (fun u _ => (d u).hasDerivWithinAt) (fun u _ => b u) z (Ico_subset_Icc_self i)
  rw [sub_zero] at l
  rw [e]
  exact l.trans (mul_le_mul_of_nonneg_left i.2.le ((norm_nonneg _).trans (b x)))

theorem periodic_uniform {f g : ℝ → ℝ → E} {z : E} (p : ∀ t,Function.Periodic (f t) tau)
    (d : ∀ t x,HasDerivAt (f t) (g t x) x)
    (b : ∀ ε : ℝ,0<ε → ∀ᶠ t in atTop, ∀ x,‖g t x‖<ε)
    (v : Tendsto (fun t => f t 0) atTop (𝓝 z)) :
    TendstoUniformly f (fun _ => z) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε ep
  filter_upwards [b (ε/2/tau) (div_pos (half_pos ep) tp),
    Metric.tendsto_nhds.mp v (ε/2) (half_pos ep)] with t u j
  intro x
  have h := periodic_gap (p t) (d t) (fun y => (u y).le) x
  rw [div_mul_cancel₀ _ tp.ne'] at h
  rw [dist_comm]
  rw [←dist_eq_norm] at h
  exact (dist_triangle _ (f t 0) _).trans_lt (by linarith only [h,j])

theorem aligned_modelT (b x : ℝ) :
    HasDerivAt (fun u => modelT (u+b)) ((K (x+b):ℂ)*(Complex.I*modelT (x+b))) x := by
  apply ((modelT_d (x+b)).scomp x ((hasDerivAt_id' x).add_const b)).congr_deriv
  rw [one_smul]

theorem aligned_modelX (b x : ℝ) :
    HasDerivAt (fun u => modelX (u+b)) (modelT (x+b)) x := by
  apply ((modelX_d (x+b)).scomp x ((hasDerivAt_id' x).add_const b)).congr_deriv
  rw [one_smul]

theorem t_period (x : ℝ) : modelT (x+tau)=modelT x := by
  rw [modelT,modelT,mul_add,show rho*tau=Model.ell from rho_eq,Model.T_p]

theorem x_period (x : ℝ) : modelX (x+tau)=modelX x := by
  rw [modelX,modelX,mul_add,show rho*tau=Model.ell from rho_eq,Model.X_p]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.periodic_uniform
#print axioms BernoulliFlow.Evolution.t_period
#print axioms BernoulliFlow.Evolution.x_period
