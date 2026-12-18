import SolitonClassification.Paired.Cost

/-! # Bounding the sine height by a closing projection -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

theorem from_zero {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (e : f 0=0)
    (p : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t) {x : ℝ} (h : 0 ≤ x) : 0 ≤ f x := by
  have m : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt) (fun t ht => p t (interior_subset ht))
  simpa only [e] using m (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

theorem lower_sine {x : ℝ} (h : 0 ≤ x) : x-x^3/6 ≤ sin x := by
  apply sub_nonneg.mp
  apply from_zero (f:=fun t => sin t-(t-t^3/6)) (g:=fun t => cos t-(1-t^2/2)) _ _ _ h
  · intro t
    have i := hasDerivAt_id' t
    apply ((hasDerivAt_sin t).sub (i.sub ((i.pow 3).div_const 6))).congr_deriv
    ring
  · norm_num
  · exact fun _ _ => sub_nonneg.mpr one_sub_sq_div_two_le_cos

theorem upper_cos_aux {x : ℝ} (h : 0 ≤ x) : cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  apply from_zero (f:=fun t => 1-t^2/2+t^4/24-cos t)
    (g:=fun t => sin t-(t-t^3/6)) _ _ _ h
  · intro t
    have i := hasDerivAt_id' t
    apply (((((i.pow 2).div_const 2).const_sub 1).add ((i.pow 4).div_const 24)).sub
      (hasDerivAt_cos t)).congr_deriv
    ring
  · norm_num
  · exact fun _ ht => sub_nonneg.mpr (lower_sine ht)

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

theorem upper_sine {x : ℝ} (h : 0 ≤ x) : sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  apply from_zero (f:=fun t => t-t^3/6+t^5/120-sin t)
    (g:=fun t => 1-t^2/2+t^4/24-cos t) _ _ _ h
  · intro t
    have i := hasDerivAt_id' t
    apply (((i.sub ((i.pow 3).div_const 6)).add ((i.pow 5).div_const 120)).sub
      (hasDerivAt_sin t)).congr_deriv
    ring
  · norm_num
  · exact fun _ ht => sub_nonneg.mpr (upper_cos_aux ht)

theorem lower_cos_aux {x : ℝ} (h : 0 ≤ x) : 1-x^2/2+x^4/24-x^6/720 ≤ cos x := by
  apply sub_nonneg.mp
  apply from_zero (f:=fun t => cos t-(1-t^2/2+t^4/24-t^6/720))
    (g:=fun t => t-t^3/6+t^5/120-sin t) _ _ _ h
  · intro t
    have i := hasDerivAt_id' t
    apply ((hasDerivAt_cos t).sub (((((i.pow 2).div_const 2).const_sub 1).add
      ((i.pow 4).div_const 24)).sub ((i.pow 6).div_const 720))).congr_deriv
    ring
  · norm_num
  · exact fun _ ht => sub_nonneg.mpr (upper_sine ht)

theorem cos_upper (x : ℝ) : cos x ≤ 1-x^2/2+x^4/24 := by
  rcases le_total 0 x with h|h
  · exact upper_cos_aux h
  simpa only [cos_neg,neg_sq,show (-x)^4=x^4 by ring] using upper_cos_aux (neg_nonneg.mpr h)

theorem cos_lower (x : ℝ) : 1-x^2/2+x^4/24-x^6/720 ≤ cos x := by
  rcases le_total 0 x with h|h
  · exact lower_cos_aux h
  simpa only [cos_neg,neg_sq,show (-x)^4=x^4 by ring,show (-x)^6=x^6 by ring] using lower_cos_aux (neg_nonneg.mpr h)

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

theorem discriminant (x : ℝ) (h : 15/8 ≤ x) :
    (0.3*x-0.5)^2 ≤ 4*(0.24*x-0.4)*(0.02*x^2-1/24) := by
  have i : 0 ≤ x-15/8 := sub_nonneg.mpr h
  linarith only [i,mul_nonneg i (sq_nonneg (x-15/8-0.4)),
    sq_nonneg (x-15/8),(show (0:ℝ) ≤ (x-15/8)^3 by exact pow_nonneg i _)]

theorem quadratic (x v : ℝ) (h : 15/8 ≤ x) :
    0 ≤ 0.24*x-0.4-(0.3*x-0.5)*v+(0.02*x^2-1/24)*v^2 := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4*(0.24*x-0.4) by linarith)
  linarith only [sq_nonneg (2*(0.24*x-0.4)-(0.3*x-0.5)*v),
    mul_le_mul_of_nonneg_right (discriminant x h) (sq_nonneg v)]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem shifted_cosine {u : ℝ} (h : u^2 ≤ 5/2) :
    cos u ≤ 0.24*ω₀^2+0.6*cos (ω₀*u) := by
  have i : 15/8 ≤ ω₀^2 := by linarith [b.base.X_range,b.eq]
  have j : ω₀^2*u^2 ≤ 6 := by
    linarith only [mul_le_mul (show ω₀^2 ≤ 12/5 by linarith [b.base.X_range,b.eq]) h
      (sq_nonneg _) (by norm_num)]
  linarith only [cos_upper u,cos_lower (ω₀*u),quadratic (ω₀^2) (u^2) i,
    mul_le_mul_of_nonneg_right j (show 0 ≤ (ω₀*u)^4 by positivity)]

theorem sine_majorant {x : ℝ} (h : x ∈ Icc (0:ℝ) π) :
    sin x ≤ 0.24*ω₀^2+0.6*cos (ω₀*x-ω₀*π/2) := by
  have i : |x-π/2| ≤ 1.575 := abs_le.mpr (by constructor <;> linarith [h.1,h.2,pi_lt_d2])
  have j : (x-π/2)^2 ≤ 5/2 := by
    linarith [sq_abs (x-π/2),pow_le_pow_left₀ (abs_nonneg _) i 2]
  rw [show ω₀*x-ω₀*π/2=ω₀*(x-π/2) by ring]
  simpa only [cos_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add] using shifted_cosine b j

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.upper_cos_aux
#print axioms ClosedSimilarity.Paired.cos_upper
#print axioms ClosedSimilarity.Paired.cos_lower
#print axioms ClosedSimilarity.Paired.discriminant
#print axioms ClosedSimilarity.Paired.quadratic
#print axioms ClosedSimilarity.Paired.shifted_cosine
#print axioms ClosedSimilarity.Paired.sine_majorant
