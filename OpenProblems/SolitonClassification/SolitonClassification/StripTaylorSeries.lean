import SolitonClassification.PhysicalStripBoundary
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
open Complex Set Filter Metric
open scoped Topology ENNReal NNReal
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

def realTaylorSeries (k:ℝ→ℝ) (t:ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  .ofScalars ℂ (fun n=>((iteratedDeriv n k t:ℝ):ℂ)/(n.factorial:ℂ))

theorem realTaylor_germ {k:ℝ→ℝ} {H:ℝ} {f:ℂ→ℂ} (r:Represents k H f) (t:ℝ) :
    HasFPowerSeriesAt f (realTaylorSeries k t) (t:ℂ) := by
  have jets (n:ℕ) : (∀s:ℝ,AnalyticAt ℂ (iteratedDeriv n f) (s:ℂ)) ∧
      ∀s:ℝ,iteratedDeriv n f (s:ℂ)=((iteratedDeriv n k s:ℝ):ℂ) := by
    induction n with
    | zero => simpa using And.intro r.axis r.trace
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨fun s=>(ih.1 s).deriv,restriction_derivative ih.1 ih.2⟩
  have eq : realTaylorSeries k t=.ofScalars ℂ (fun n=>iteratedDeriv n f (t:ℂ)/(n.factorial:ℂ)) := by
    unfold realTaylorSeries
    simp only [(jets _).2]
  rw [eq]
  exact (r.axis t).hasFPowerSeriesAt

private theorem closedBall_in_strip {t:ℝ} {H:ℝ} {r:ℝ≥0} (hr:(r:ℝ)<H) :
    closedBall (t:ℂ) r⊆strip H := by
  intro z hz
  have im := abs_im_le_norm (z-(t:ℂ))
  simp only [sub_im,ofReal_im,sub_zero] at im
  rw [mem_closedBall,dist_eq_norm] at hz
  exact im.trans_lt (hz.trans_lt hr)

theorem strip_le_taylor_radius {k:ℝ→ℝ} {H:ℝ} {f:ℂ→ℂ} (r:Represents k H f)
    (hol:AnalyticOnNhd ℂ f (strip H)) (t:ℝ) :
    ENNReal.ofReal H≤(realTaylorSeries k t).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro q hq
  by_cases pos:0<q
  · have df : DifferentiableOn ℂ f (closedBall (t:ℂ) q) :=
      fun z hz=>(hol z (closedBall_in_strip (ENNReal.coe_lt_ofReal.mp hq) hz)).differentiableAt.differentiableWithinAt
    have hb:=df.hasFPowerSeriesOnBall pos
    rw [← hb.hasFPowerSeriesAt.eq_formalMultilinearSeries (realTaylor_germ r t)]
    exact hb.r_le
  · have zero:=nonpos_iff_eq_zero.mp (le_of_not_gt pos)
    simp [zero]

end ClosedSimilarity.CurvatureStrip
