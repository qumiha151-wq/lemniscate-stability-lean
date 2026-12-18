import SolitonClassification.Turning.Theorem

/-! # Closed tangent lifts and the first harmonic -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

/-- A lifting of a periodic unit tangent with zero displacement. -/
structure Lifted (θ k : ℝ → ℝ) (m : ℝ) : Prop where
  d : ∀ t, HasDerivAt θ (k t) t
  inc : ∀ t, θ (t+tau)=θ t + m*tau
  x : av (fun t => cos (θ t)) = 0
  y : av (fun t => sin (θ t)) = 0

theorem periodic_translate {f : ℝ → ℝ} (p : Function.Periodic f tau) (s : ℝ) :
    Function.Periodic (fun t => f (t+s)) tau := by
  intro t;dsimp only;rw [add_right_comm,p]

theorem derivative_translate {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t)
    (s t : ℝ) : HasDerivAt (fun x => f (x+s)) (g (t+s)) t := by
  simpa only [Function.comp_def,mul_one] using
    (d (t+s)).comp t ((hasDerivAt_id' t).add_const s)

namespace Lifted
variable {θ k : ℝ → ℝ} (p : Lifted θ k 1)
include p

theorem turn (t : ℝ) : θ (t+tau)=θ t+tau := by rw [p.inc,one_mul]

theorem cos_p : Function.Periodic (fun t => cos (θ t)) tau := by
  intro t;dsimp only;rw [p.turn,tau,cos_add_two_pi]

theorem sin_p : Function.Periodic (fun t => sin (θ t)) tau := by
  intro t;dsimp only;rw [p.turn,tau,sin_add_two_pi]

theorem closed (s c : ℝ) : av (fun t => sin (θ (t+s)-c))=0 := by
  have h := cont p.d
  simp only [sin_sub]
  rw [av_sub (by fun_prop) (by fun_prop),av_ms,av_ms]
  have a := av_shift p.cos_p s
  have b := av_shift p.sin_p s
  rw [a,b,p.x,p.y];ring

end Lifted

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

/-- Fix the additive constant of the angle error and the origin of arclength. -/
theorem normal_form {θ k : ℝ → ℝ} (p : Lifted θ k 1) (c : Continuous k) :
    ∃ (s : ℝ) (f : ℝ → ℝ), Axial f (fun t => k (t+s)-1) ∧
      av (fun t => sin (t+f t)) = 0 := by
  let g (t : ℝ) := θ t-t
  let F (t : ℝ) := g t-av g
  have ct := cont p.d
  have cg : Continuous g := by unfold g;fun_prop
  have cf : Continuous F := cg.sub continuous_const
  have pf : Function.Periodic F tau := by
    intro t;unfold F g;rw [p.turn];ring
  have df (t : ℝ) : HasDerivAt F (k t-1) t :=
    ((p.d t).sub (hasDerivAt_id' t)).sub_const _
  obtain ⟨s,h,_⟩ := phase pf cf
  refine ⟨s,fun t => F (t+s),⟨periodic_translate pf s,derivative_translate df s,
    by fun_prop,?_,h⟩,?_⟩
  · rw [av_shift pf]; unfold F; rw [av_sub cg continuous_const,av_c,sub_self]
  · refine (av_eq ?_).trans (p.closed s (s+av g))
    intro t;unfold F g;congr 1;ring

theorem sin_second (x y : ℝ) :
    |sin (x+y)-sin x-cos x*y| ≤ 1/2*y^2 := by
  have p := cos_second (x-π/2) y
  rw [show x-π/2+y=x+y-π/2 by ring,cos_sub_pi_div_two,cos_sub_pi_div_two,
    sin_sub_pi_div_two,neg_mul,←sub_eq_add_neg] at p
  exact p

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

/-- Closure costs a second order error in the first Fourier mode. -/
theorem first_bound {f : ℝ → ℝ} (cf : Continuous f)
    (h : av (fun t => sin (t+f t))=0) : |firstC f| ≤ rms f^2 := by
  let R (t : ℝ) := sin (t+f t)-si 1 t-f t*co 1 t
  have e : av R = -firstC f/2 := by
    unfold R firstC
    rw [av_sub (by fun_prop) (by fun_prop),av_sub (by fun_prop) (by fun_prop),av_si,h]
    ring
  have cr : Continuous R := by unfold R;fun_prop
  have r (t : ℝ) : |R t| ≤ 1/2*f t^2 := by
    unfold R;rw [si_one,co_one,mul_comm (f t)];exact sin_second _ _
  have a := av_le cr ((cf.fun_pow 2).const_mul (1/2)) (fun t => (abs_le.mp (r t)).2)
  have b := av_le (((cf.fun_pow 2).const_mul (1/2)).neg) cr (fun t => (abs_le.mp (r t)).1)
  change av (fun t => -(1/2*f t^2)) ≤ _ at b
  rw [av_neg,av_sm,e] at b
  rw [e,av_sm] at a
  rw [rsq,abs_le]
  constructor <;> linarith only [a,b]

theorem axial_gap {f g : ℝ → ℝ} (p : Axial f g) :
    4*rms f^2-1.5*firstC f^2 ≤ rms g^2 ∧ firstC f^2 ≤ 2*rms g^2 := by
  constructor <;> linarith only [p.secondary,p.mass_r,sq_nonneg (rms (rest f))]

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.Lifted.closed
#print axioms ClosedSimilarity.Minimum.normal_form
#print axioms ClosedSimilarity.Minimum.sin_second
#print axioms ClosedSimilarity.Minimum.first_bound
#print axioms ClosedSimilarity.Minimum.axial_gap
