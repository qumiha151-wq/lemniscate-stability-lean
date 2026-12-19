import BernoulliFlow.AngularMotion

/-! # An integrable estimate uniform over the moving coordinate -/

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

theorem dec_d (c : ForwardImmersion) (b t : ℝ) :
    HasDerivAt (dec c b) (dec c b t*(-b*clockRate c t)) t :=
  ((time_d c t).const_mul (-b)).exp

theorem tail {f d : ℝ → E} {u v b M : ℝ} (ub : u≤v) (p : 0<b) (m : 0<M)
    (df : ∀ t≥u, HasDerivAt f (d t) t)
    (i : ∀ t≥u, ‖d t‖ ≤ clockRate c t*(M*dec c b t)) :
    dist (f v) (f u) ≤ M/b*dec c b u := by
  let B (t : ℝ) := M/b*dec c b u-M/b*dec c b t
  have k (t : ℝ) : HasDerivAt B (clockRate c t*(M*dec c b t)) t := by
    apply (((dec_d c b t).const_mul (M/b)).const_sub _).congr_deriv
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a:=u) (b:=v) (f:=fun t => f t-f u) (f':=d)
    (fun x hx => ((df x hx.1).sub_const _).continuousAt.continuousWithinAt)
    (fun x hx => ((df x hx.1).sub_const _).hasDerivWithinAt)
    (B:=B) (by simp [B]) k (fun t ht => i t ht.1) (right_mem_Icc.mpr ub)
  rw [dist_eq_norm]
  exact h.trans (sub_le_self _ (mul_pos (div_pos m p) (dec_pos ..)).le)

def TailSmall (f : ℝ → ℝ → E) : Prop :=
  ∀ ε : ℝ,0<ε → ∃ T : ℝ,∀ u≥T,∀ v≥T,∀ x,dist (f u x) (f v x)<ε

theorem tails {f d : ℝ → ℝ → E} {g : Field} (a : Inside c s) (r : Rapid c g)
    (df : ∀ t,0<t → ∀ x, HasDerivAt (fun y => f y x) (d t x) t)
    (h : ∀ t x, ‖d t x‖ ≤ clockRate c t*|g t (x+offset c t)|) : TailSmall f := by
  obtain ⟨b,M,p,m,i⟩ := r
  intro ε ep
  have q := (a.exp_limit p).const_mul (M/b)
  rw [mul_zero] at q
  obtain ⟨T,k⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (i.and (q.eventually (gt_mem_nhds ep))))
  have l (u : ℝ) (tu : T≤u) (v : ℝ) (uv : u≤v) (x : ℝ) : dist (f v x) (f u x)<ε := by
    apply lt_of_le_of_lt _ (k u tu).2.2
    refine tail (f:=fun t => f t x) (d:=fun t => d t x) uv p m
      (fun t ht => df t (k t (tu.trans ht)).1 x) ?_
    intro t ht
    exact (h t x).trans (mul_le_mul_of_nonneg_left ((k t (tu.trans ht)).2.1 _)
      (clock_pos c t).le)
  refine ⟨T,fun u tu v tv x => ?_⟩
  rcases le_total v u with e|e
  · exact l v tv u e x
  rw [dist_comm];exact l u tu v e x
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.tail
#print axioms BernoulliFlow.Evolution.tails
