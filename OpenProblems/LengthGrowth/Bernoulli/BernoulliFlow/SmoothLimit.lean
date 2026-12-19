import BernoulliFlow.UnitFrames

/-! # All arclength derivatives converge to the same oriented lemniscate -/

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

open Smoothing (Close curve_limit)

theorem path_p (c : ForwardImmersion) (t : ℝ) : Function.Periodic (path c t) 1 := by
  intro x;rw [path,path,mul_add,mul_one,pos_p c t]

theorem target_p (b : ℝ) (u : ℂ) : Function.Periodic (target b u) 1 := by
  intro x;rw [target,target,mul_add,mul_one,add_right_comm,x_period]

theorem orientation_close {b : ℝ} {u : ℂ} (k : Oriented c b u) (p : ‖u‖=1) :
    Close (movingFrame c).T (fixedFrame b u p).T := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendstoUniformly_iff.mp k ε ep] with t h
  intro x _
  have j := h (tau*x)
  rw [dist_comm,dist_eq_norm] at j
  rw [dist_zero_left];exact j

theorem path_close {b : ℝ} {u : ℂ}
    (p : TendstoUniformly (pos c) (fun x => u*modelX (x+b)) atTop) :
    Close (path c) (fun _ => target b u) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendstoUniformly_iff.mp p (tau*ε) (mul_pos tp ep)] with t h
  intro x _
  have j := h (tau*x)
  rw [dist_comm,dist_eq_norm] at j
  rw [dist_zero_left,Pi.sub_apply,Pi.sub_apply,path,target,←smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tp),inv_mul_lt_iff₀ tp]
  exact j

/-- No time-dependent translation or rotation of the plane is applied. -/
def SmoothLimit (c : ForwardImmersion) : Prop :=
  ∃ (b : ℝ) (u : ℂ), ‖u‖=1 ∧ ∀ i : ℕ,
    TendstoUniformly (fun t => iteratedDeriv i (path c t)) (iteratedDeriv i (target b u)) atTop

theorem Inside.smooth_limit (a : Inside c s) : SmoothLimit c := by
  obtain ⟨b,h⟩ := a.fixed_phase
  have k : Aligned c b := h
  obtain ⟨u,p,w⟩ := k.direction a
  have q : Oriented c b u := w
  refine ⟨b,u,p,fun i => ?_⟩
  have l := curve_limit (movingFrame c) (fixedFrame b u p)
    a.moving_controlled (fixed_controlled b) k.energy (orientation_close q p)
    (path_d c) (target_d b u p) (path_close (k.position a q)) i
  apply Metric.tendstoUniformly_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp l ε ep] with t m
  intro x
  have g := (periodic_all (path_p c t) i).sub (periodic_all (target_p b u) i)
  obtain ⟨z,hz,e⟩ := g.exists_mem_Ico one_pos x 0
  rw [zero_add] at hz
  have v := m z (Ico_subset_Icc_self hz)
  rw [dist_zero_left] at v
  rw [dist_comm,dist_eq_norm,←Pi.sub_apply,e]
  exact v
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.smooth_limit
