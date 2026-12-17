import LengthGrowth.Winding.Limits

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {K : ℝ → ℝ} {P : ℝ → ℂ} {C : ℝ}
variable {r L ε : ℝ → ℝ} {Z X T : ℝ → ℝ → ℂ} {k V : ℝ → ℝ → ℝ}

/-- First order distribution law. Both the bound and the convergence
of the error are uniform over *all* real one-Lipschitz test functions.
The coefficient can depend on the test and is periodic in the phase. -/
def FirstOrder (r L : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ) : Prop :=
  ∃ (B : ℝ) (D : (ℂ → ℝ) → ℝ → ℝ), 0 < B ∧
    (∀ f, Test f → Function.Periodic (D f) (2*Real.pi) ∧ ∀ q, |D f q| ≤ B) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, ∀ f, Test f →
      |L t * (mean (r t) (Z t) (V t) f - uniform f) - D f (-(L t))| < δ

/-- The limiting diameter, centre, radial error and first correction
for the probability measure along the loop. -/
structure Distribution (r L : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ) : Prop where
  origin : ∀ t, 0 ≤ t → (0:ℂ) ∈ range (Z t)
  centred : ∀ t, 0 ≤ t → mean (r t) (Z t) (V t) (fun w => w.re) = 0 ∧
    mean (r t) (Z t) (V t) (fun w => w.im) = 0
  width : ∃ m, 41/20 < m ∧
    Tendsto (fun t => Metric.diam (range (Z t)) / r t) atTop (𝓝 m)
  radial : ∃ d, 1/2 ≤ d ∧
    Tendsto (fun t => L t * mean (r t) (Z t) (V t) defect) atTop (𝓝 d)
  estimates : ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop, 1/2 ≤ L t * mean (r t) (Z t) (V t) defect ∧
    ∀ f, Test f → L t * |mean (r t) (Z t) (V t) f - uniform f| ≤ B
  limiting : ∀ f, Test f → Tendsto (fun t => mean (r t) (Z t) (V t) f)
    atTop (𝓝 (uniform f))
  expansion : FirstOrder r L Z V

namespace Family
variable (a : Family K P C r L ε Z X T k V)
include a

theorem expansion : FirstOrder r L Z V := by
  have hc := a.model.nonneg
  refine ⟨72*C+4*Real.pi,fun f => correction K P (reflect f),by positivity,
    fun f hf => ⟨hf.reflected.periodic K P,
    a.model.correction_bound a.cont hf.reflected⟩,?_⟩
  intro δ hδ
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_order.mp (loss_limit C a.long a.smaller)).2 δ hδ] with t ht hd
  intro f hf
  have h := (a.arc t ht).expansion a.cont hf.reflected
  rw [hf.reflect_mean] at h
  rw [a.measure t ht f hf]
  exact h.trans_lt hd

theorem estimates :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop, 1/2 ≤ L t * mean (r t) (Z t) (V t) defect ∧
      ∀ f, Test f → L t * |mean (r t) (Z t) (V t) f - uniform f| ≤ B := by
  obtain ⟨B,D,hB,hD,he⟩ := a.expansion
  refine ⟨1+B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),a.long.eventually (eventually_ge_atTop 1),
    he 1 zero_lt_one] with t ht hl h
  refine ⟨a.lower ht hl,fun f hf => ?_⟩
  have u := h f hf
  have v := (hD f hf).2 (-(L t))
  rw [← abs_of_pos (a.arc t ht).pos,← abs_mul]
  exact (abs_le.mpr (by constructor <;> linarith only [abs_lt.mp u,abs_le.mp v]))

theorem distribution : Distribution r L Z V := by
  refine ⟨fun t ht => (a.centre t ht).1, fun t ht => (a.centre t ht).2, a.diameter,
    ⟨_,a.deficit,a.defect_limit⟩,a.estimates,?_,a.expansion⟩
  intro f hf
  obtain ⟨B,_,hb⟩ := a.estimates
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (tendsto_const_nhds.div_atTop a.long (a := B))
  filter_upwards [eventually_ge_atTop (0:ℝ),hb] with t ht hd
  rw [Real.dist_eq,le_div_iff₀ (a.arc t ht).pos,mul_comm]
  exact hd.2 f hf

end Family

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Family.expansion
#print axioms LengthGrowth.Winding.Family.estimates
#print axioms LengthGrowth.Winding.Family.distribution
