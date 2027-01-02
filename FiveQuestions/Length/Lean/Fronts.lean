module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Time averages on the space of open profiles. -/
public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FiveQuestions.Fronts

theorem cut (x y k : ℝ) : |min x k - min y k| ≤ |x-y| := by
  rcases le_total x k with hx|hx <;> rcases le_total y k with hy|hy
  · rw [min_eq_left hx,min_eq_left hy]
  · rw [min_eq_left hx,min_eq_right hy,abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · rw [min_eq_right hx,min_eq_left hy,abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [min_eq_right hx,min_eq_right hy,sub_self,abs_zero]
    exact abs_nonneg _

/-- The total measure need not be finite, and G need not be integrable.
Its increment is integrable, and G vanishes off a set of finite measure. -/
theorem same_ends {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} {G : X → ℝ} {s : Set X}
    (ht : MeasurePreserving T μ μ)
    (hs : MeasurableSet s) (hf : μ s ≠ ∞)
    (hg : Measurable G) (hp : ∀ x, 0 ≤ G x) (hz : ∀ x ∉ s, G x = 0)
    (hd : Integrable (fun x => G (T x)-G x) μ) :
    (∫ x, G (T x)-G x ∂μ) = 0 := by
  let H (n : ℕ) (x : X) := min (G x) (n : ℝ)
  have hH (n : ℕ) : Integrable (H n) μ := by
    have hC : Integrable (s.indicator (fun _ => (n : ℝ))) μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const (C := (n : ℝ)) hf)
    apply hC.mono' (hg.min measurable_const).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    dsimp [H]
    rw [abs_of_nonneg (le_min (hp x) (Nat.cast_nonneg n))]
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h]
      exact min_le_right _ _
    · rw [hz x h,Set.indicator_of_notMem h,min_eq_left (Nat.cast_nonneg n)]
  let F (n : ℕ) (x : X) := H n (T x)-H n x
  have hi (n : ℕ) : Integrable (F n) μ :=
    (ht.integrable_comp_of_integrable (hH n)).sub (hH n)
  have hv (n : ℕ) : (∫ x, F n x ∂μ) = 0 := by
    dsimp [F]
    have hT : Integrable (fun x => H n (T x)) μ := ht.integrable_comp_of_integrable (hH n)
    rw [integral_sub hT (hH n)]
    exact sub_eq_zero.mpr (ht.integral_comp' (H n))
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop
      (𝓝 (∫ x, G (T x)-G x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => |G (T x)-G x|) (fun n => (hi n).aestronglyMeasurable) hd.abs
    · intro n
      refine Eventually.of_forall (fun x => ?_)
      rw [Real.norm_eq_abs]
      exact cut _ _ _
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨m,hm⟩ := exists_nat_gt (max (G (T x)) (G x))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with n hn
      have hl := le_trans hm.le (Nat.cast_le.mpr hn)
      simp only [F,H,min_eq_left ((le_max_left _ _).trans hl),
        min_eq_left ((le_max_right _ _).trans hl)]
  simp only [hv] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Derivative at one material point after the change of density.
k is the normalized curvature and g the arclength factor. -/
theorem local_current {k g φ : ℝ → ℝ} (h p b : ℝ) {t v d a : ℝ}
    (hk : HasDerivAt k (-d-k t*v) t) (hg : HasDerivAt g v t) (h1 : g t = 1)
    (hp : HasDerivAt φ a (k t)) :
    HasDerivAt (fun r => φ (k r)*g r)
      (((φ (k t)-k t*a)*v+b*p*h)-(b*p*h+a*d)) t := by
  convert (hp.comp t hk).mul hg using 1
  <;> first | rfl | (simp only [Function.comp_apply,h1]; ring)

theorem rate {x y m Z β c : ℝ}
    (hm : 1 ≤ m) (hz : 2*m ≤ Z) (hc : 0 < c) (hb : c ≤ β)
    (hs : β = 2*m*(x+y)) :
    c/(2*Z) ≤ x ∨ c/(2*Z) ≤ y := by
  have h : 0 < 2*Z := by linarith
  by_contra hn
  have hx : x < c/(2*Z) := lt_of_not_ge (fun h => hn (Or.inl h))
  have hy : y < c/(2*Z) := lt_of_not_ge (fun h => hn (Or.inr h))
  have he : 0 < x+y := pos_of_mul_pos_right (by linarith : 0 < 2*m*(x+y)) (by linarith)
  nlinarith only [(lt_div_iff₀ h).mp hx,(lt_div_iff₀ h).mp hy,hs,hb,
    mul_le_mul_of_nonneg_right hz he.le]

theorem two_crossings {m n Z : ℝ} (hm : 1 ≤ m) (hn : 0 ≤ n)
    (he : 2*m+n ≤ Z) (hz : Z ≤ 2) : m = 1 ∧ n = 0 := by
  constructor <;> linarith

#print axioms cut
#print axioms same_ends
#print axioms local_current
#print axioms rate
#print axioms two_crossings
end FiveQuestions.Fronts
