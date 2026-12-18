import SolitonClassification.Paired.Rotation

/-! # The error from the comparison fields -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

def adjusted (k K e : ℝ) := k-K+k*e/2

theorem shift_identity {Q n k K r e g f : ℝ}
    (eq : n=Q+k*g+(k-K)*r) (kn : k=f*K) :
    Q+k*(g-r*e/2)=n-r*adjusted k K e ∧
    Q*n-(k^2-K^2)/2*(1-f*(1+e)) =
      form r f n (adjusted k K e)-k*(g-r*e/2)*n-(1+f)*k^2*e^2/8 := by
  rw [eq,kn,form,adjusted]
  constructor <;> ring

theorem form_bounds {f r κ : ℝ} (n y : ℝ)
    (fp : 0 ≤ f) (d : r^2 ≤ 2*(1+f)*(1-κ)) :
    κ*n^2 ≤ form r f n y ∧ κ*(n-r*y)^2 ≤ form r f n y := by
  have b (z v : ℝ) : κ*z^2 ≤ form r f z v := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(1+f) by positivity)
    unfold form
    linarith only [sq_nonneg ((1+f)*v-r*z),mul_le_mul_of_nonneg_right d (sq_nonneg z)]
  refine ⟨b n y,?_⟩
  rw [show form r f n y=form r f (n-r*y) (-y) by unfold form;ring]
  exact b _ _

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

theorem first_split {P n Q b : ℝ} (i : 0.5*n^2 ≤ P) (j : 0.5*(Q+b)^2 ≤ P) :
    0.06*Q^2-4.89*b^2 ≤ 0.25*P-b*n := by
  have t : 0 ≤ 0.0575*n^2-b*n+4.35*b^2 := by
    linarith only [sq_nonneg (23*n-200*b),sq_nonneg b]
  linarith only [t,sq_nonneg (Q+9*b),i,j]

theorem second_split {P n Q b : ℝ} (i : 0.7*n^2 ≤ P) (j : 0.7*(Q+b)^2 ≤ P) :
    0.156*Q^2-2.38*b^2 ≤ 0.5*P-b*n := by
  have t : 0 ≤ 0.147*n^2-b*n+1.702*b^2 := by
    linarith only [sq_nonneg (147*n-500*b),sq_nonneg b]
  have v : 0 ≤ 0.203*(Q+b)^2-0.156*Q^2+0.675*b^2 := by
    linarith only [sq_nonneg (47*Q+203*b),sq_nonneg b]
  linarith only [t,v,i,j,sq_nonneg b]

theorem error_sq {a e g : ℝ} (k : ℝ)
    (i : |e| ≤ 0.011* |a|) (j : |g| ≤ 0.008* |a|) :
    k^2*e^2 ≤ 0.000121*(a^2*k^2) ∧ (k*g)^2 ≤ 0.000064*(a^2*k^2) := by
  have z {x y : ℝ} (l : |x| ≤ y* |a|) : x^2 ≤ y^2*a^2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) l 2
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (z i) (sq_nonneg k),
    mul_le_mul_of_nonneg_left (z j) (sq_nonneg k)]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

def loss (M : ℝ) := 0.000344+0.000008*M

theorem first_cost {f r n y a k g e Q M : ℝ}
    (fn : 0 ≤ f) (v : f ≤ 1+M/2) (mn : 0 ≤ M) (rn : |r| ≤ 1)
    (i : |e| ≤ 0.011* |a|) (j : |g| ≤ 0.008* |a|) (eq : Q+k*g=n-r*y) :
    0.06*Q^2-loss M*a^2*k^2 ≤
      0.25*form r f n y-k*g*n-(1+f)*k^2*e^2/8 := by
  have rs := pow_le_pow_left₀ (abs_nonneg _) rn 2
  rw [sq_abs,one_pow] at rs
  obtain ⟨u,w⟩ := form_bounds n y fn (by linarith : r^2 ≤ 2*(1+f)*(1-0.5))
  rw [←eq] at w
  obtain ⟨c,d⟩ := error_sq k i j
  have b := mul_le_mul (show 1+f ≤ 2+M/2 by linarith) c (by positivity) (by positivity)
  unfold loss
  linarith only [first_split u w,b,d,sq_nonneg (a*k),mul_nonneg mn (sq_nonneg (a*k))]

theorem second_cost {f r n y a k g e Q : ℝ}
    (fn : 0.7 ≤ f) (v : f ≤ 1.25) (rn : |r| ≤ 1)
    (i : |e| ≤ 0.011* |a|) (j : |g| ≤ 0.008* |a|) (eq : Q+k*g=n-r*y) :
    0.156*Q^2-0.000188*a^2*k^2 ≤
      0.5*form r f n y-k*g*n-(1+f)*k^2*e^2/8 := by
  have rs := pow_le_pow_left₀ (abs_nonneg _) rn 2
  rw [sq_abs,one_pow] at rs
  obtain ⟨u,w⟩ := form_bounds n y (by linarith : 0 ≤ f)
    (by linarith : r^2 ≤ 2*(1+f)*(1-0.7))
  rw [←eq] at w
  obtain ⟨c,d⟩ := error_sq k i j
  have b := mul_le_mul (show 1+f ≤ 2.25 by linarith) c (by positivity) (by norm_num)
  linarith only [second_split u w,b,d,sq_nonneg (a*k)]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

def density (a ω₀ β t k f Q n c : ℝ) :=
  Q*n-(k^2-K a t^2)/2*(1-f*(1+r₂ a t))+
  β*c*(mix a ω₀*k*n-adj a ω₀ t*adjusted k (K a t) (r₂ a t))+β^2*mass a ω₀*t^2

variable {a ω₀ t k f c Q n : ℝ} (b : Band a ω₀) (h : Box a t)
    (kn : 0 ≤ k) (cf : c^2=1-t^4) (sc : k=f*K a t)
    (eq : n=Q+k*r₁ a t+(k-K a t)*rho a t)
include b h kn cf sc eq

theorem first_payment {M : ℝ} (β : ℝ) (fn : 0 ≤ f) (v : f ≤ 1+M/2) (mn : 0 ≤ M) :
    0.06*Q^2-loss M*a^2*k^2+β^2*(mass a ω₀*t^2-first a ω₀ t k/3) ≤
      density a ω₀ β t k f Q n c := by
  obtain ⟨e,j⟩ := shift_identity (e:=r₂ a t) eq sc
  have d := first_bound b h kn cf fn
  rw [show first a ω₀ t k=4*0.75*(first a ω₀ t k/3) by ring] at d
  have l := absorb_rotation β n (adjusted k (K a t) (r₂ a t)) (by norm_num) fn h.rho_bound d
  unfold density
  linarith only [j,l,first_cost fn v mn h.rho_bound h.r₂_bound h.r_bound e]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

variable {a ω₀ t k f c Q n : ℝ} (b : Band a ω₀) (h : Box a t)
    (kn : 0 ≤ k) (cf : c^2=1-t^4) (sc : k=f*K a t)
    (eq : n=Q+k*r₁ a t+(k-K a t)*rho a t)
include b h kn cf sc eq

theorem second_payment (β : ℝ) (fn : 0.7 ≤ f) (v : f ≤ 1.25) :
    0.156*Q^2-0.000188*a^2*k^2+β^2*(mass a ω₀*t^2-second a ω₀ t k/2) ≤
      density a ω₀ β t k f Q n c := by
  obtain ⟨e,j⟩ := shift_identity (e:=r₂ a t) eq sc
  have d := second_bound b h kn cf fn
  rw [show second a ω₀ t k=4*0.5*(second a ω₀ t k/2) by ring] at d
  have l := absorb_rotation β n (adjusted k (K a t) (r₂ a t)) (by norm_num) (by linarith : 0 ≤ f) h.rho_bound d
  unfold density
  linarith only [j,l,second_cost fn v h.rho_bound h.r₂_bound h.r_bound e]

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.shift_identity
#print axioms ClosedSimilarity.Paired.form_bounds
#print axioms ClosedSimilarity.Paired.first_split
#print axioms ClosedSimilarity.Paired.second_split
#print axioms ClosedSimilarity.Paired.error_sq
#print axioms ClosedSimilarity.Paired.first_cost
#print axioms ClosedSimilarity.Paired.second_cost
#print axioms ClosedSimilarity.Paired.first_payment
#print axioms ClosedSimilarity.Paired.second_payment
