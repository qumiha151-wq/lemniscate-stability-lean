import BernoulliFlow.MomentGrowth

/-! # A geometric criterion involving no curvature derivatives -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow

/-- The test only uses the two positions relative to their centroids,
their unit tangents, and their signed curvatures. -/
def wins (p : ClosedFrenetCurve) (a : Copy) (b : ℝ) : Prop :=
  p.period=a.path.period ∧
  coeff p^2/4*(∫ x in (0:ℝ)..p.period,(G p x-b*normalShift p a.path x)^2) ≤
    coeff p*b*(∫ x in (0:ℝ)..p.period,cost p a.path x)

theorem trial (p : ClosedFrenetCurve) (a : Copy) (l : p.period=a.path.period) (b : ℝ) :
    coeff p*b*(∫ x in (0:ℝ)..p.period,cost p a.path x)-
    coeff p^2/4*(∫ x in (0:ℝ)..p.period,(G p x-b*normalShift p a.path x)^2) ≤ loss p := by
  rw [←comparison p a.path l a.critical]
  exact test_bound p b (shift_c p a.path)

theorem reference_values (a : Copy) :
    entropy a.path=23328*π^4/Model.ell^4 ∧ loss a.path=0 ∧
    (∀ x,G a.path x=0) ∧ (∀ x,J a.path x=0) :=
  ⟨a.exact_entropy,stationary a.path a.expands,a.radial,a.critical⟩

theorem growth_test (c : ForwardImmersion) (hf : c.IsNormalFEF)
    (tst : ∀ᶠ t in atTop,∃ a : Copy,∃ b : ℝ,wins (profile c t) a b) :
    c.HasQuarterLengthBound := by
  apply eventual_nonneg c hf
  filter_upwards [tst] with t ht
  obtain ⟨a,b,l,h⟩ := ht
  exact (sub_nonneg.mpr h).trans (trial _ a l b)

/-- A solution violating the quarter bound must have arbitrarily late
times at which every equal-period comparison fails at once. -/
theorem obstruction (c : ForwardImmersion) (hf : c.IsNormalFEF)
    (bad : ¬c.HasQuarterLengthBound) (T : ℝ) :
    ∃ t : ℝ,T≤t ∧ 0<t ∧ loss (profile c t)<0 ∧
      ∀ a : Copy,∀ b : ℝ,¬wins (profile c t) a b := by
  have u : ¬∀ᶠ t in atTop,0≤loss (profile c t) :=
    fun h => bad (eventual_nonneg c hf h)
  rw [eventually_atTop] at u
  push Not at u
  obtain ⟨t,h,m⟩ := u (max T 1)
  refine ⟨t,(le_max_left ..).trans h,zero_lt_one.trans_le ((le_max_right ..).trans h),m,?_⟩
  rintro a b ⟨l,e⟩
  exact m.not_ge ((sub_nonneg.mpr e).trans (trial _ a l b))

end BernoulliFlow

#print axioms BernoulliFlow.trial
#print axioms BernoulliFlow.reference_values
#print axioms BernoulliFlow.growth_test
#print axioms BernoulliFlow.obstruction
