module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Two corrections of the local oscillator and the barriers on a
cone of nondegenerate ellipses. The differential estimates of the
truncated expansion are analytical inputs. -/
public noncomputable section
open Filter Set
namespace FiveQuestions.LocalEllipse

/-- The potentially resonant numerator would be both even and odd
under simultaneous reversal of the two spatial coordinates. -/
theorem first_mean {f : ℝ → ℝ → ℝ}
    (h₀ : ∀ x y, f (-x) (-y) = f x y)
    (h₁ : ∀ x y, f (-x) y = -f x y)
    (h₂ : ∀ x y, f x (-y) = f x y) :
    ∀ x y, f x y = 0 := by
  intro x y
  linarith only [h₀ x y, h₁ x (-y), h₂ x y]

theorem denominator {n l m : ℕ} (hn : 0 < n)
    (h : n ≠ 1 ∨ 0 < l ∨ 0 < m) :
    n ≤ 2*(n+l+m-1) := by
  omega

/-- E is the squared amplitude, w the squared momentum, B the
squared distance from the origin. The quotient correction cancels
the change of height during each half-period. -/
theorem ratio_identity {E B c h b r : ℝ} (he : 0 < E) (hr : 0 < r)
    (hB : c*E = c*r^2+B) :
    (-b*B/(3*r) - b/2*((c*r^2-B)/(3*r)))/E -
    h*(-2*b*h/(3*r))/E^2 =
      -b/(3*r)*(c/2-2*(h/E)^2) := by
  field_simp
  nlinarith only [congrArg (fun x : ℝ => b*E*x) hB]

theorem ratio_derivative {H E V : ℝ → ℝ} {b t p q r : ℝ}
    (he : 0 < E t) (hh : HasDerivAt H p t) (he' : HasDerivAt E q t)
    (hv : HasDerivAt V r t) :
    HasDerivAt (fun x => (H x - b*V x/2) / E x)
      ((p-b*r/2)/(E t) - (H t-b*V t/2)*q/(E t)^2) t := by
  have hu := (hh.sub ((hv.const_mul b).div_const 2)).div he' he.ne'
  convert hu using 1 <;> first | rfl | (simp only [Pi.sub_apply]; field_simp)

/-- Uniformly positive gap in the ratio drift at a contact. -/
theorem gap {j η c J : ℝ} (hc : 4*η^2 ≤ c)
    (hj : |j-J| ≤ η/4) (h : J = η/2) :
    7/8*η^2 ≤ c/2-2*j^2 := by
  rw [abs_le] at hj
  nlinarith only [hc,mul_nonneg (show 0 ≤ 3*η/4-j by linarith)
    (show 0 ≤ 3*η/4+j by linarith)]

theorem margin {h J j η C E h₁ : ℝ} (hp : 0 < C)
    (hh : |h₁-h| ≤ η/6) (hj : |J-j| ≤ η/6)
    (hh₀ : η/2 < h₁) (hj₀ : η/2 < J) (he : 2*h ≤ C*E) :
    η/(2*C) < E ∧ η/4 < j := by
  rw [abs_le] at hh hj
  have ht : 0 ≤ η := by linarith only [hh.1,hh.2]
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · linarith

/-- Local freezing fixes the ratio and gives a stress lower bound. -/
theorem ratio_floor {j h E c w y η : ℝ}
    (he : 0 < E) (hc : 0 < c) (hw : 0 ≤ w)
    (hy : y ≤ c*E) (hh : h^2 ≤ w*y)
    (hj : h = E*j) (hl : η^2 ≤ j^2) :
    η^2*E/c ≤ w := by
  rw [div_le_iff₀ hc]
  apply le_of_mul_le_mul_right _ he
  rw [hj] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hl (sq_nonneg E),
    mul_le_mul_of_nonneg_left hy hw]

/-- No crossing in the direction opposite to the strict derivative.
    The trajectory is followed in reversed arclength. -/
theorem contact {f : ℝ → ℝ} {a x d : ℝ}
    (ha : a < x) (hd : HasDerivAt f d x)
    (h : ∀ t, a < t → t < x → f x ≤ f t) :
    d ≤ 0 := by
  refine le_of_tendsto hd.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ha)] with y hy
  have hv := h (x+y) (by linarith [hy.1]) (by linarith [hy.2])
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hy.2.le) (sub_nonneg.mpr hv)

theorem stay {f : ℝ → ℝ} {a b J : ℝ} (hab : a ≤ b)
    (hc : Continuous f) (hi : J < f a)
    (hd : ∀ t ∈ Ioc a b, f t = J → ∃ d, 0 < d ∧ HasDerivAt f d t) :
    J < f b := by
  by_contra! hh
  have h₀ : {t | f t = J} ∩ Icc a b ≠ ∅ := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hc.continuousOn ⟨hh,hi.le⟩
    exact Set.nonempty_iff_ne_empty.mp ⟨t,he,ht⟩
  have h₁ : IsCompact ({t | f t = J} ∩ Icc a b) :=
    isCompact_Icc.inter_left (isClosed_eq hc continuous_const)
  obtain ⟨t,ht,hmin⟩ := h₁.exists_isMinOn
    (Set.nonempty_iff_ne_empty.mpr h₀) continuous_id.continuousOn
  have htj : f t = J := ht.1
  have hat : a < t := lt_of_le_of_ne ht.2.1 (by intro h; rw [h,htj] at hi; exact lt_irrefl _ hi)
  obtain ⟨d,hp,hf⟩ := hd t ⟨hat,ht.2.2⟩ htj
  apply hp.not_ge
  apply contact hat hf
  intro u hau hut
  rw [htj]
  by_contra! hx
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hau.le hc.continuousOn ⟨hx.le,hi.le⟩
  have hv' : t ≤ v := hmin (show v ∈ {t | f t = J} ∩ Icc a b from
    ⟨he,hv.1,le_trans hv.2 (le_trans hut.le ht.2.2)⟩)
  exact hut.not_ge (hv'.trans hv.2)

#print axioms first_mean
#print axioms denominator
#print axioms ratio_identity
#print axioms ratio_derivative
#print axioms gap
#print axioms margin
#print axioms ratio_floor
#print axioms contact
#print axioms stay
end FiveQuestions.LocalEllipse
