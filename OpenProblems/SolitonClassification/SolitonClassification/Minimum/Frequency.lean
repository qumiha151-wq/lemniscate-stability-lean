import SolitonClassification.Minimum.Closure

/-! # A quarter turn gives the same gap for curvature -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

/-- Differentiation rotates the first harmonic by a quarter period.
Use the very same gap for the primitive and its derivative. -/
theorem curvature_gap {f g v : ℝ → ℝ} (p : Axial f g)
    (d : ∀ t, HasDerivAt g (v t) t) (cv : Continuous v) :
    4*rms g^2-1.5*firstC f^2 ≤ rms v^2 := by
  have pg := period_d p.pf p.df
  have pv := period_d pg d
  have a := av_parts p.pf (co_p 1) p.df (co_d 1) p.cg (by fun_prop)
  have b := av_parts p.pf (si_p 1) p.df (si_d 1) p.cg (by fun_prop)
  norm_num only [Int.cast_one,one_mul,neg_one_mul,mul_neg,av_neg,p.phase] at a b
  let s := π/2
  have m : av (fun t => g (t+s)*si 1 t)=0 := by
    rw [translate pg (si_p 1)]
    simp only [s,si_one,sin_sub_pi_div_two,mul_neg,av_neg]
    simp only [co_one] at a
    linarith only [a]
  have e : firstC (fun t => g (t+s)) = -firstC f := by
    unfold firstC;rw [translate pg (co_p 1)]
    simp only [s,si_one,co_one,cos_sub_pi_div_two] at *
    linarith only [b]
  have h : Axial (fun t => g (t+s)) (fun t => v (t+s)) :=
    ⟨periodic_translate pg s,derivative_translate d s,by fun_prop,
      by rw [av_shift pg,av_int p.pf p.df p.cg],m⟩
  have j := (axial_gap h).1
  rwa [rms_shift pg,rms_shift pv,e,neg_sq] at j

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

/-- The admissible first-mode fraction needs only one scalar parameter. -/
theorem mode_fraction {x X d Q : ℝ} (hd : 0<d)
    (a : |x| ≤ X) (b : 4*X-1.5*x^2 ≤ d) (c : x^2 ≤ 2*d)
    (e : 4*d-1.5*x^2 ≤ Q) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 32*r ≤ d*(1+3*r)^2 ∧
      4-3*r ≤ Q/d := by
  refine ⟨x^2/(2*d),by positivity,by rw [div_le_iff₀ (by positivity)];linarith only [c],?_,?_⟩
  · have i : 8*|x| ≤ 2*d+3*x^2 := by linarith only [a,b]
    have j := pow_le_pow_left₀ (by positivity) i 2
    rw [mul_pow,sq_abs] at j
    field_simp
    linarith only [j]
  · field_simp;linarith only [e]

theorem closed_gap {θ k v : ℝ → ℝ} (p : Lifted θ k 1)
    (d : ∀ t, HasDerivAt k (v t) t) (cv : Continuous v)
    (hd : 0 < rms (fun t => k t-1)^2) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 32*r ≤ rms (fun t => k t-1)^2*(1+3*r)^2 ∧
      4-3*r ≤ rms v^2/rms (fun t => k t-1)^2 := by
  obtain ⟨s,f,h,l⟩ := normal_form p (cont d)
  obtain ⟨a,b⟩ := axial_gap h
  have j (t : ℝ) : HasDerivAt (fun x => k (x+s)-1) (v (t+s)) t :=
    (derivative_translate d s t).sub_const _
  have e := curvature_gap h j (by fun_prop)
  have pk : Function.Periodic (fun t => k t-1) tau := by
    intro t
    have q := h.pf
    have r := period_d q h.df (t-s)
    simpa only [show t-s+tau+s=t+tau by ring,sub_add_cancel] using r
  have pv := period_d pk (g:=v) (fun t => (d t).sub_const 1)
  have z := rms_shift pk s
  rw [z] at a b e
  rw [rms_shift pv] at e
  exact mode_fraction hd (first_bound h.cf l) a b e

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.curvature_gap
#print axioms ClosedSimilarity.Minimum.mode_fraction
#print axioms ClosedSimilarity.Minimum.closed_gap
