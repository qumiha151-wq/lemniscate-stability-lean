module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! Identities and inequalities for the exponential window in Exponential.
P and W solve the two spatial resolvent equations. The convolution
representation and the high stress estimates remain in the paper. -/
public noncomputable section
open MeasureTheory Set
namespace FiveQuestions.ExponentialWindow

theorem sides (P r W v Y : ℝ) :
    Y - ((P+r-1)*(W-v)+(P-r-1)*(W+v))/2 = Y-(P-1)*W+r*v := by
  ring

theorem change {P r W v Y : ℝ → ℝ} {x u d : ℝ}
    (hp : HasDerivAt P (r x) x) (hr : HasDerivAt r (P x-1-u^2) x)
    (hw : HasDerivAt W (v x) x) (hv : HasDerivAt v (W x-d) x)
    (hy : HasDerivAt Y (d*r x) x) :
    HasDerivAt (fun t => Y t-(P t-1)*W t+r t*v t) (-u^2*v x) x := by
  convert (hy.sub ((hp.sub_const 1).mul hw)).add (hr.mul hv) using 1
  <;> first | rfl | ring

theorem inward_average {a c h : ℝ} (hh : 0 ≤ h) :
    ((1-a)*(c+a*h)+(1+a)*(c-a*h))/2 ≤ c := by
  linarith only [mul_nonneg (sq_nonneg a) hh]

theorem cutoff_bound {P r M U V W : ℝ}
    (hr : |r| ≤ P-1) (hu : U ≤ M) (hv : V ≤ M)
    (hw : 47/100*(P*M) ≤ ((P+r)*U + (P-r)*V)/2)
    (hW : W = P*M - ((P+r-1)*U + (P-r-1)*V)/2) :
    M ≤ W ∧ W ≤ 53/100*(P*M)+M := by
  obtain ⟨hl,hh⟩ := abs_le.mp hr
  have hP : 1 ≤ P := by linarith
  constructor
  · linarith only [hW, mul_le_mul_of_nonneg_left hu (show 0 ≤ P+r-1 by linarith),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ P-r-1 by linarith)]
  · linarith only [hu,hv,hw,hW]

theorem coefficient : (476:ℝ)/1000 <
    3/5 * (1-8/35+(8/35)^2/2-(8/35)^3/6) ∧
    ((1:ℝ)-47/100)^2 < 47/100*(3/5) := by norm_num

theorem two_sides {P r u m : ℝ} (hm : 0 ≤ m) (hr : |r| ≤ P-1) :
    P^2*m*u^2 + (P^2*m*(P-1-u^2) + 8/5*P*m*r^2) ≤
      m*((P-1+r)^3+(P-1-r)^3)/2 + 5*P*m*(P-1) := by
  obtain ⟨hl,hh⟩ := abs_le.mp hr
  have hP : 1 ≤ P := by linarith
  have h0 : r^2 ≤ (P-1)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ P-1-r by linarith)
      (show 0 ≤ P-1+r by linarith)]
  have h1 : (P-1)*(2*P-1)+(3-7/5*P)*r^2 ≤ 5*P*(P-1) := by
    nlinarith only [hP,h0,mul_nonneg (show 0 ≤ P by linarith) (sq_nonneg r)]
  linarith only [mul_le_mul_of_nonneg_left h1 hm]

def loss (P r m : ℝ) :=
  m*((P-1+r)^3+(P-1-r)^3)/2 + 5*P*m*(P-1)

theorem boundary_flux {P r : ℝ → ℝ} {x u : ℝ}
    (hp : HasDerivAt P (r x) x) (hr : HasDerivAt r (P x-1-u^2) x)
    (hx : 0 < P x) :
    HasDerivAt (fun y => (P y)^((8:ℝ)/5)*r y)
      ((P x)^2*(P x)^((-2:ℝ)/5)*(P x-1-u^2)
            + 8/5*P x*(P x)^((-2:ℝ)/5)*(r x)^2) x := by
  have h1 : (P x)^((8:ℝ)/5) = (P x)^2*(P x)^((-2:ℝ)/5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    norm_num
  have h2 : (P x)^((8:ℝ)/5-1) = P x*(P x)^((-2:ℝ)/5) := by
    conv_rhs => lhs; rw [← Real.rpow_one (P x)]
    rw [← Real.rpow_add hx]
    norm_num
  convert (hp.rpow_const (p := (8:ℝ)/5) (Or.inl hx.ne')).mul hr using 1
  <;> first | rfl | (rw [h1,h2]; ring)

def weight (P : ℝ → ℝ) (t : ℝ) := (P t)^((-2:ℝ)/5)
def amount (P u : ℝ → ℝ) (t : ℝ) := (P t)^2*weight P t*u t^2
def term (P r : ℝ → ℝ) (t : ℝ) := loss (P t) (r t) (weight P t)
def flux (P r u : ℝ → ℝ) (t : ℝ) :=
  (P t)^2*weight P t*(P t-1-u t^2) + 8/5*P t*weight P t*r t^2

/-- Estimate on a low sublevel arc, with the two endpoint signs included. -/
theorem low_arc {P r u : ℝ → ℝ} {a b : ℝ} (hle : a ≤ b)
    (ha : r a ≤ 0) (hb : 0 ≤ r b)
    (h : ∀ t ∈ Icc a b, 0 < P t ∧ |r t| ≤ P t - 1 ∧
      HasDerivAt P (r t) t ∧ HasDerivAt r (P t-1-u t^2) t)
    (hi : IntervalIntegrable (amount P u) volume a b)
    (hj : IntervalIntegrable (term P r) volume a b)
    (hk : IntervalIntegrable (flux P r u) volume a b) :
    (∫ t in a..b, amount P u t) ≤ ∫ t in a..b, term P r t := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun y => (P y)^((8:ℝ)/5)*r y) (flux P r u t) t := by
    rw [uIcc_of_le hle] at ht
    obtain ⟨hp,_,hdp,hdr⟩ := h t ht
    exact boundary_flux hdp hdr hp
  have hw := intervalIntegral.integral_mono_on hle (hi.add hk) hj (by
    intro t ht
    obtain ⟨hp,hr,_⟩ := h t ht
    exact two_sides (u := u t) (Real.rpow_nonneg hp.le ((-2:ℝ)/5)) hr)
  rw [intervalIntegral.integral_add hi hk,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hk] at hw
  have h₀ := (h a ⟨le_rfl,hle⟩).1
  have h₁ := (h b ⟨hle,le_rfl⟩).1
  linarith only [hw,
    mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg h₀.le ((8:ℝ)/5)) ha,
    mul_nonneg (Real.rpow_nonneg h₁.le ((8:ℝ)/5)) hb]

/-- A quantitative remnant of the negative square, including additive errors. -/
theorem absorption {A G X E R : ℝ} (hX : 0 ≤ X) (hE : 0 ≤ E)
    (hg : 0 ≤ G)
    (hu : A ≤ X+E) (hf : 47/100*G ≤ 3/5*X+E)
    (h : R^2 ≤ A*G) :
    53/100*R - 3/5*X ≤ -X/1000 + 2*E := by
  have he : 0 ≤ 599/1000*X + 2*E := by positivity
  by_contra! h'
  have hh := pow_lt_pow_left₀
    (show 599/1000*X + 2*E < 53/100*R by linarith only [h']) he
    (show (2 : ℕ) ≠ 0 by decide)
  have hh' := mul_le_mul hu hf (show 0 ≤ 47/100*G by positivity)
    (show 0 ≤ X+E by positivity)
  linarith only [hh,hh',h,sq_nonneg X,sq_nonneg E,mul_nonneg hX hE]

theorem high_cost {H D Z Y M : ℝ} (hp : 0 < H)
    (h : Y ≤ D/H^2+H^2*M) (hm : M ≤ H^6*(H^5*Z + D/H^10)) :
    Y ≤ 2*(D/H^2) + H^13*Z := by
  have he := mul_le_mul_of_nonneg_left hm (sq_nonneg H)
  have hi : H^2*(H^6*(H^5*Z+D/H^10)) = H^13*Z+D/H^2 := by
    field_simp
  rw [hi] at he
  linarith only [h,he]

theorem decay {A B c d q X F E : ℝ} (hc : 0 < c)
    (ha : A+c*(q+X) ≤ B+E)
    (hy : d*F ≤ q+X+B+E) :
    A+c*d*F ≤ (1+c)*(B+E) := by
  linarith only [ha,mul_le_mul_of_nonneg_left hy hc.le]

/-- The divergence discarded in (2). Both flux terms on the right
of the integrated identity carry minus signs. -/
theorem divergence {x a b c : ℝ} {W V u r f g : ℝ → ℝ}
    (hW : HasDerivAt W (V x) x) (hV : HasDerivAt V a x)
    (hu : HasDerivAt u (r x) x) (hr : HasDerivAt r b x)
    (hf : HasDerivAt f (g x) x) (hg : HasDerivAt g c x) :
    HasDerivAt (fun t => W t*(2*r t*f t-2*u t*g t)+2*V t*u t*f t)
      (W x*(2*b*f x-2*u x*c)+4*V x*r x*f x+2*a*u x*f x) x := by
  convert (hW.mul (((hr.const_mul 2).mul hf).sub
    ((hu.const_mul 2).mul hg))).add (((hV.const_mul 2).mul hu).mul hf) using 1
  <;> first | rfl | (simp only [Pi.mul_apply,Pi.sub_apply]; ring)

#print axioms sides
#print axioms change
#print axioms inward_average
#print axioms cutoff_bound
#print axioms coefficient
#print axioms two_sides
#print axioms boundary_flux
#print axioms low_arc
#print axioms absorption
#print axioms high_cost
#print axioms decay
#print axioms divergence
end FiveQuestions.ExponentialWindow
